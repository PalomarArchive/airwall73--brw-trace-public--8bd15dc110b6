"""Build all configured Lake targets serially after bootstrapping pinned dependencies.

This is an additional check of the actual Lake configuration. For individual
module evidence and a stricter Lean allocation cap, use serial.py separately.
"""
from datetime import datetime, timezone
import json
from pathlib import Path
import re
import sys

from guard import guarded, local_env
from replay import source_record
from serial import ROOT, build_plan, checked_env, digest, lock
from serial_evidence import require


def project_record():
    jobs = build_plan(None, ["MergedAudit", "Challenge"])
    sources = sorted((k, sha) for k, (_, _, sha, _) in jobs.items())
    value = digest((source_record() + json.dumps(sources)).encode())
    return value, jobs


def main():
    stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S-%fZ")
    work = ROOT / "build/lake" / stamp
    work.mkdir(parents=True)
    print(work, flush=True)
    with (ROOT / "build/serial.lock").open("a+b") as f:
        lock(f)
        logs = []
        out = ROOT / ".lake/build/lib/lean"
        exe, _, _ = checked_env(ROOT / ".lake/packages", out, logs.append, 3840)
        before, jobs = project_record()
        bin_dir = Path(exe).parent
        env = local_env(work / "tmp", bin_dir)
        for name in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN", "LAKE"):
            env.pop(name, None)
        env["LEAN_SYSROOT"] = str(bin_dir.parent)
        lake = bin_dir / ("lake.exe" if sys.platform == "win32" else "lake")
        log = work / "lake.log"
        with log.open("xb") as stream:
            result = guarded([lake, "--no-cache", "build"], env, output=stream, merge=True, budget_mib=3840)
        text = log.read_text(encoding="utf-8", errors="replace")
        result.pop("output")
        print(result, flush=True)
        if result["exit"]:
            print(text[-1800:], file=sys.stderr)
            raise SystemExit(result["exit"])
        require(before == project_record()[0], "Sources changed during Lake build")
        for name, (_, rel, _, _) in jobs.items():
            for ext in (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig"):
                require((out / rel.with_suffix(ext)).is_file(), f"Missing Lake output {name}{ext}")
        lines = [s for s in text.splitlines() if re.search(r"declaration uses .sorry.", s)]
        require(len(lines) == 2 and all("Challenge.lean" in s for s in lines), "Unexpected admissions")
        summary = dict(toolchain=logs[0].splitlines()[0], command="lake --no-cache build",
                       lean_num_threads=1, project_sha256=before, modules=len(jobs),
                       intentional_challenge_warnings=len(lines), **result)
        with (work / "lake.json").open("x", encoding="utf-8", newline="\n") as fp:
            print(json.dumps(summary, indent=2), file=fp)
        print("Lake targets checked", len(jobs), "modules")


if __name__ == "__main__":
    main()
