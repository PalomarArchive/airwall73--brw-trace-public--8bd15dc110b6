"""Trace a successful serial.py run back to individual compiler invocations.

Read-only on the build and log trees. Print a TSV index to stdout. A cached
entry is accepted only when its entire source closure, all tagged module artifacts and
a successful direct invocation agree. Interrupted sessions contribute only
complete individual jobs. See docs/VERIFICATION-MERGED.md.
"""
import argparse
import json
from pathlib import Path
import re
import sys

from serial import ROOT, artifacts, build_plan, digest, module_names


HEADER = re.compile(r"^\[(\d+)/(\d+)\] ([\w.]+) sha256=([0-9a-f]{64}) (cached|compile)$", re.M)
EXIT = re.compile(r"^exit=0 seconds=([0-9.]+) max_system_pct=([0-9.]+)$", re.M)
MEMORY = re.compile(r"^flags=-j 1 -M 4000 windows_working_set_limit=(\d+(?:G|M)iB) guard=78%$")
PINS = re.compile(r"^pin (.+) ([0-9a-f]{40})$", re.M)


def require(test, msg):
    if not test:
        raise ValueError(msg)


def read(path):
    return path.read_text(encoding="utf-8-sig")


def records(s, plan):
    """Yield accepted module records in a single topologically sorted run."""
    seen = set()
    headers = list(HEADER.finditer(s))
    for i, match in enumerate(headers):
        n, _, name, sha, how = match.groups()
        if name not in plan:
            continue
        _, _, want, parents = plan[name]
        if sha != want or not seen.issuperset(parents):
            continue
        block = s[match.end():headers[i + 1].start() if i + 1 < len(headers) else len(s)]
        if how == "compile":
            ok = EXIT.search(block)
            if not ok:
                continue
            diag = block[:ok.start()]
            require(float(ok[2]) < 78 and
                    not re.search(r"\bdeclaration uses .sorry.|^.*: error[:(]", diag, re.M),
                    "unexpected output for " + name)
            yield name, (n, ok[1], ok[2], diag.count(": warning"), digest(diag.encode()), diag)
        else:
            yield name, None
        seen.add(name)


def targets_in(line):
    """Mirror serial.py, including named targets before the sorted --all tail."""
    names = list(filter(None, line.split(" targets=", 1)[1].split(",")))
    if " all=True " in line:
        names.extend(module_names())
    return names


def main():
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("--packages", type=Path, default=ROOT / ".lake/packages")
    a.add_argument("--index", type=Path, help="Save the TSV index to a new file instead of stdout")
    a.add_argument("--out", type=Path, default=ROOT / "build/lean")
    a.add_argument("--history", type=Path, action="append", default=[])
    a.add_argument("--transcript", type=Path,
                   help="Also save successful compiler output as UTF-8 JSON lines (new file only)")
    a.add_argument("--all", action="store_true", help="Require coverage of every BRW module")
    a.add_argument("log", type=Path, help="Successful serial.py run to verify")
    args = a.parse_args()
    final = args.log.resolve(strict=True)
    s = read(final)
    libs = args.packages.resolve(strict=True)
    last = s.splitlines()[-1]
    require(last.startswith("END ") and last.endswith("failed=0 exit=0"), last)
    modules = [m[3][4:] for m in HEADER.finditer(s) if m[3].startswith("BRW.")]
    if args.all:
        require(set(modules) == {p.stem for p in (ROOT / "BRW").glob("*.lean")}, "incomplete BRW set")
        require(" all=True " in s.splitlines()[0], "missing --all")
    targets = targets_in(s.splitlines()[0])
    plan = build_plan(libs, targets)
    steps = list(HEADER.finditer(s))
    require(list(plan) == [m[3] for m in steps], "incomplete or unordered run")
    require(all(int(h[1]) == i and int(h[2]) == len(plan) for i, h in enumerate(steps, 1)),
            "unexpected job numbers")
    compiled = sum(m[5] == "compile" for m in steps)
    want = f"BRW={len(modules)} total={len(plan)} compiled={compiled} cached={len(plan)-compiled} "
    require(want in last, "unexpected totals")
    require(list(plan) == [n for n, _ in records(s, plan)], "stale source or failed verification")
    manifest = (ROOT / "lake-manifest.json").read_bytes()
    pins = [(p["name"].strip("«»"), p["rev"]) for p in json.loads(manifest)["packages"]]
    version = s.splitlines()[1]
    require("version " + read(ROOT / "lean-toolchain").strip().split(":v")[-1] + "," in version,
            "toolchain mismatch")
    require(PINS.findall(s) == pins and MEMORY.match(s.splitlines()[2]), "pin or flag mismatch")
    key = digest(manifest + version.encode())
    history = [ROOT / "build/logs", final.parent, *args.history]
    logs = {p.resolve() for folder in history for p in folder.glob("*.log") if p.name <= final.name}
    evidence = {}
    for logfile in sorted(logs, key=lambda p: p.name):
        data = read(logfile)
        lines = data.splitlines()
        if len(lines) < 3 or lines[1] != version or PINS.findall(data) != pins:
            continue
        flag = MEMORY.match(lines[2])
        if not flag:
            continue
        for name, record in records(data, plan):
            if record:
                evidence[name] = (logfile.name, flag[1], *record)
    missing = set(plan) - set(evidence)
    require(not missing, "no matching direct build record for " + ", ".join(sorted(missing)))
    keys = {}
    rows = []
    for name, (folder, rel, sha, parents) in plan.items():
        signature = digest((key + sha + "".join(keys[m] for m in parents)).encode())
        obj = args.out / rel.with_suffix(".olean")
        obj_sha = artifacts(obj)
        require(read(obj.with_suffix(".verified")) == signature + obj_sha, "bad tag for " + name)
        keys[name] = signature
        src = (folder / rel).read_bytes()
        rows.append((name, sha, digest(src.replace(b"\r\n", b"\n")), signature, obj_sha,
                     *evidence[name][:-1]))
    if args.transcript:
        with args.transcript.open("x", encoding="utf-8", newline="\n") as dest:
            for name in plan:
                logfile, limit, n, secs, pct, _, _, diag = evidence[name]
                entry = dict(module=name, sha256=plan[name][2], session=logfile, job=n,
                             limit=limit, exit=0, seconds=secs, system_pct=pct, output=diag)
                print(json.dumps(entry, ensure_ascii=False), file=dest)
    if args.index:
        sys.stdout = args.index.open("x", encoding="utf-8", newline="\n")
    print("#", version)
    print("# final", final.name, last)
    print("# modules", len(plan), "BRW", len(modules), "direct", len(evidence),
          "peak_system_pct", max(float(v[4]) for v in evidence.values()))
    print("module", "sha256", "lf_sha256", "input_signature", "artifacts_sha256", "session",
          "limit", "job", "seconds", "system_pct", "warnings", "output_lf_sha256", sep="\t")
    for row in rows:
        print(*row, sep="\t")


if __name__ == "__main__":
    try:
        main()
    except ValueError as exc:
        sys.exit(str(exc))
