"""Check a committed snapshot and the accompanying evidence offline.

Requires Python 3.11+, PyYAML, Git and pdftotext. No network access, Lean
installation or build directory is needed. Use --static before rebuilding
a port to check just the layout, copied sources and paper inventory.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import sys

import merged_audit
import preflight
import proof_scan
import serial_check
import upstream
from lake_build import project_record
from preflight import AXIOMS, REPO, TARGETS, git
from replay import export_targets, source_record
from serial import ROOT, build_plan
from serial_evidence import read, require


EVIDENCE = REPO / "evidence"


def tool(name, *args, brief=False):
    result = subprocess.run([sys.executable, "-X", "utf8", ROOT / "tools" / name, *args],
                            cwd=REPO, encoding="utf-8", stdout=subprocess.PIPE, check=True)
    text = result.stdout.strip()
    print(text.splitlines()[-1] if brief else text)


def check_sources(packages, baseline):
    # The Git object checks use the committed bytes. All subsequent checks
    # use this checkout and must therefore see the same tracked files.
    require(not git("diff", "--name-only", "HEAD", "--"), "Uncommitted tracked changes")
    files = preflight.tree("HEAD")
    preflight.layout(files, packages)
    preflight.documentation(files)
    preflight.statements(files)
    preflight.metadata(files)
    preflight_modules = {k for k in files if k.endswith(".lean")}
    modules = {f"lean/{rel.as_posix()}" for _, rel, _, _ in
               build_plan(None, ["MergedAudit", "Challenge"]).values()}
    require(preflight_modules == modules, "Tracked sources and import graph differ")
    proof_scan.scan()
    upstream.check({key: None for key in upstream.PINS})
    tool("port_check.py", *(["--baseline", baseline] if baseline else []))
    tool("merged_scope.py", "--check-record", brief=True)
    tool("merged_audit.py")
    return files


def good_run(record, label):
    require(record["exit"] == 0 and record["seconds"] >= 0 and
            0 <= record["max_system_pct"] < 77, "Incomplete run " + label)


def check_lake(data, version):
    sha, plan = project_record()
    require(data["project_sha256"] == sha and data["modules"] == len(plan), "Stale Lake build")
    require(data["toolchain"] == version and data["command"] == "lake --no-cache build"
            and data["lean_num_threads"] == 1 and data["intentional_challenge_warnings"] == 2,
            "Unexpected Lake build")
    good_run(data, "lake")
    print("Lake", len(plan), "modules", data["seconds"], "seconds")


def check_replay(data, version):
    require(data["toolchain"] == version and data["source_sha256"] == source_record(), "Stale comparison")
    require(data["built_by"] in ("Lake", "serial.py") and data["sandbox"] is False, "Local profile")
    programs = data["executable_sha256"]
    require(data["con_ron_jobs"] == 1 and {"lean", "lake", "leanexport", "leanchecker", "con-ron"}
            <= set(programs) and all(re.fullmatch("[0-9a-f]{64}", h) for h in programs.values()),
            "Incomplete executable records")
    cfg = json.loads((ROOT / "comparator.json").read_bytes())
    require(data["theorem_names"] == TARGETS and data["export_targets"] == export_targets(cfg)
            and data["permitted_axioms"] == cfg["permitted_axioms"], "Different Comparator targets")
    require(re.fullmatch(r"Canonical[a-f0-9]{24}\.Challenge", data["challenge_alias"]),
            "Unexpected canonical module name")
    require(data["challenge_dependencies"] == {"core": 1, "mathlib": 1}, "Challenge dependencies")
    for side in ("challenge", "solution"):
        item = data[side]
        info = item["meta"]
        require(info["format"]["version"] == "3.1.0" and info["lean"]["githash"] in version,
                "Unexpected exporter or toolchain")
        require(item["theorems"] == sorted(TARGETS) and item["bytes"] > 0 and
                re.fullmatch("[0-9a-f]{64}", item["sha256"]), "Unexpected " + side + " export")
        allowed = AXIOMS | ({"sorryAx"} if side == "challenge" else set())
        require(item["axioms"] == sorted(allowed), "Unexpected " + side + " axioms")
    phases = data["phases"]
    mandatory = {"compile-challenge", "source-deps", "export-challenge",
                 "export-solution", "comparator", "con-ron"}
    require(mandatory <= set(phases) <= mandatory | {"nanoda"}, "Incomplete comparison")
    for phase in mandatory:
        good_run(phases[phase], phase)
    verdict = phases["comparator"]["verdict"]
    require("Your solution is okay!" in verdict and "Lean default kernel accepts the solution" in verdict,
            "Missing Lean verdict")
    other = phases["con-ron"]
    require(other["mode"] == "verified" and
            re.fullmatch(r"con-ron: accepted [1-9]\d* declarations \(--verified\)", other["verdict"]),
            "Missing con-ron verdict")
    print("Comparison", data["built_by"], "Lean accepted,", other["verdict"])
    if "nanoda" in phases:
        print("NanoDa (advisory) exit", phases["nanoda"]["exit"])


def proof_records(evidence, packages):
    log, = evidence.glob("*.log")
    index = evidence / "proofs.tsv"
    jobs = evidence / "proofs.jsonl"
    serial_check.verify(log, index, jobs, packages)
    version = read(log).splitlines()[1]
    rows, names = merged_audit.entries()
    stats = {"rows": rows}
    tables = {}
    records = merged_audit.transcript(jobs, names, stats=stats, tables=tables)
    for name, table in tables.items():
        require(read(evidence / name) == table, "Reachability differs in " + name)
    content = merged_audit.signature_index(records)
    require(read(REPO / "docs/MERGED-SIGNATURES.md") == content, "Source or signature index differs")
    captured = [json.loads(line) for line in read(jobs).split("\n") if line]
    modules = Counter(entry["module"].split(".")[0] for entry in captured)
    solution = next(job for job in captured if job["module"] == "Solution")
    targets = merged_audit.QUERY.findall(solution["output"])
    require([n for n, _ in targets] == TARGETS and
            all(set(ax.split(", ")) == AXIOMS for _, ax in targets), "Unexpected Solution axioms")
    stats.update(modules=len(captured), solution=len(build_plan(None, ["Solution"])),
                 brw=modules["BRW"], lattice=modules["LatticeProb"],
                 branching=modules["BranchingProcess"], banned=len(proof_scan.BANNED),
                 warnings=sum(job["output"].count(": warning") for job in captured))
    return stats, version


def summary(stats):
    return (
        "| Check | Local result |\n"
        "| --- | --- |\n"
        "| Modules in the import closure of Solution, including Solution | {solution} |\n"
        "| Project dependencies of Theorem 1.1 | {main_constants} constants in {main_modules} "
        "modules, including {main_ledger} ledger declarations |\n"
        "| Project dependencies of Theorem 1.2 | {flow_constants} constants in {flow_modules} "
        "modules, including {flow_ledger} ledger declarations |\n"
        "| All proof-side modules | {modules} ({brw} BRW, {lattice} LatticeProb, "
        "{branching} BranchingProcess, 1 Solution) |\n"
        "| Project constants checked in the {checked_modules} modules imported by MergedAudit | {constants} |\n"
        "| Ledger | {rows} rows, {anchors} distinct declarations |\n"
        "| Axiom queries across the proof build | {queries} queries, {distinct_queries} distinct names |\n"
        "| Recursive dependency checks | {routes} merged, {legacy_routes} earlier checks |\n"
        "| Proof source scan | 0 hits in {banned} token categories |\n"
        "| Proof build diagnostics | 0 errors, {warnings} warnings |"
    ).format(**stats)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--static", action="store_true", help="Skip compiler and replay evidence")
    parser.add_argument("--packages", type=Path, help="Check dependency checkouts as well")
    parser.add_argument("--baseline", help="Optional pre-port commit in a local staging repository")
    args = parser.parse_args()
    files = check_sources(args.packages, args.baseline)
    if not args.static:
        stats, version = proof_records(EVIDENCE, args.packages)
        check_lake(json.loads((EVIDENCE / "lake.json").read_bytes()), version)
        check_replay(json.loads((EVIDENCE / "replay.json").read_bytes()), version)
        table = summary(stats)
        print(table)
        require(table in files["README.md"].decode(), "README figures differ")
    print("Static checks OK" if args.static else "Archived evidence agrees with the source checkout")


if __name__ == "__main__":
    main()
