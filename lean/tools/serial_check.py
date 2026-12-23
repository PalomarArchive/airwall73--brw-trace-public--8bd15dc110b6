"""Verify an archived serial.py run, index and selected compiler output.

Checks the evidence against a source checkout. Does not require any .olean
files. The direct results are extracts, not a claim that older sessions
ran to completion. Use serial.py to repeat the kernel check independently.
"""
import argparse
import csv
import json
from pathlib import Path
import re
import subprocess as sp

from serial import ROOT, build_plan, digest
from serial_evidence import HEADER, PINS, MEMORY, read, require, targets_in


def verify(log, index, transcript, packages=None, all_modules=True):
    s = read(log)
    lines = s.splitlines()
    version = lines[1]
    require("version " + read(ROOT / "lean-toolchain").strip().split(":v")[-1] + "," in version,
            "different toolchain")
    require(MEMORY.match(lines[2]), lines[2])
    manifest = (ROOT / "lake-manifest.json").read_bytes()
    pins = [(p["name"].strip("«»"), p["rev"]) for p in json.loads(manifest)["packages"]]
    require(PINS.findall(s) == pins, "different dependency pins")
    if packages is not None:
        for name, rev in pins:
            head = sp.check_output(["git", "rev-parse", "HEAD"], cwd=packages / name, text=True)
            require(head.strip() == rev, name + " checkout has the wrong revision")
    plan = build_plan(packages, targets_in(lines[0]))
    n_project = sum(k.startswith("BRW.") for k in plan)
    if all_modules:
        require(" all=True " in lines[0], "not a full build")
        require(n_project == len(list((ROOT / "BRW").glob("*.lean"))), "module count differs")
        require(set(plan) == set(build_plan(None, ["MergedAudit"])), "wrong audit closure")
        require("Solution" in plan and "Challenge" not in plan, "proof and statement mixed")
    steps = [m.groups() for m in HEADER.finditer(s)]
    direct = sum(h[-1] == "compile" for h in steps)
    require(len(steps) == len(plan), "incomplete log")
    require(lines[-1].startswith("END ") and lines[-1].endswith(
        f"BRW={n_project} total={len(plan)} compiled={direct} cached={len(plan)-direct} failed=0 exit=0"),
        "inconsistent or unsuccessful build")
    tsv = read(index).splitlines()
    require(tsv[0] == "# " + version and tsv[1] == f"# final {log.name} {lines[-1]}",
            "wrong log reference")
    rows = list(csv.DictReader(tsv[3:], delimiter="\t"))
    jobs = [json.loads(line) for line in read(transcript).split("\n") if line]
    require(len(jobs) == len(rows) == len(steps), "incomplete evidence")
    lf = manifest.replace(b"\r\n", b"\n")
    # Account for the recorded machine's git checkout conventions.
    salts = [digest(m + version.encode()) for m in (lf, lf.replace(b"\n", b"\r\n"))]
    inputs = {}
    peak = 0.0
    for i, (mod, row, job, step) in enumerate(zip(plan, rows, jobs, steps), 1):
        folder, rel, _, parents = plan[mod]
        raw = (folder / rel).read_bytes().replace(b"\r\n", b"\n")
        require(digest(raw) == row["lf_sha256"], "changed source " + mod)
        require(row["sha256"] in {digest(raw), digest(raw.replace(b"\n", b"\r\n"))},
                "unexpected source encoding " + mod)
        require(step[:4] == (str(i), str(len(plan)), mod, row["sha256"]), "job mismatch " + mod)
        require(job["module"] == mod and job["exit"] == 0 and
                all(job[k] == row[k] for k in
                    ("module", "sha256", "session", "job", "limit", "seconds", "system_pct")),
                "result mismatch " + mod)
        require(float(row["seconds"]) >= 0 and 0 <= float(row["system_pct"]) < 78, mod)
        peak = max(peak, float(row["system_pct"]))
        require(re.fullmatch("[0-9a-f]{64}", row["artifacts_sha256"]), "bad artifact digest " + mod)
        payload = row["sha256"] + "".join(inputs[p] for p in parents)
        inputs[mod] = row["input_signature"]
        salts = [k for k in salts if digest((k + payload).encode()) == inputs[mod]]
        require(salts, "source closure mismatch " + mod)
        diag = job["output"]
        require(digest(diag.encode()) == row["output_lf_sha256"], "changed diagnostic " + mod)
        require(str(diag.count(": warning")) == row["warnings"], "warning count " + mod)
        require(not re.search(r"\bdeclaration uses .sorry.|^.*: error[:(]|\bsorryAx\b", diag, re.M),
                "unexpected diagnostic " + mod)
    require(tsv[2] == f"# modules {len(plan)} BRW {n_project} direct {len(plan)} peak_system_pct {peak}",
            "summary mismatch")
    print(f"OK modules={len(plan)} BRW={n_project} successful_jobs={len(jobs)} peak_system_pct={peak}")


def main():
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("--packages", type=Path, help="Additionally verify the local checkout of each dependency")
    a.add_argument("log", type=Path)
    a.add_argument("index", type=Path)
    a.add_argument("transcript", type=Path)
    args = a.parse_args()
    verify(args.log, args.index, args.transcript, args.packages)


if __name__ == "__main__":
    main()
