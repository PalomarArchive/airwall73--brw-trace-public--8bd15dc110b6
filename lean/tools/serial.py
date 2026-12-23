"""Serial Lean verification against the Mathlib cache of the pinned checkout.

Run from the repository root, e.g.
  python lean/tools/serial.py --all
  python lean/tools/serial.py MergedMain
The output tree is private to this checkout. Never write into the package cache.
"""
import argparse
import ctypes as ct
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess as sp
import sys
import time


ROOT = Path(__file__).resolve().parents[1]
IMPORT = re.compile(r"^[ \t]*(?:(?:public|private|meta|all)[ \t]+)*import[ \t]+"
                    r"(?:all[ \t]+)?((?:BRW|BranchingProcess|LatticeProb)\.[\w.]+|Solution|Challenge)\b", re.M)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def artifacts(obj):
    """Bind the cache tag to all five parts of a Lean module, including proofs."""
    return digest("".join(digest(obj.with_suffix(ext).read_bytes()) for ext in
                          (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")).encode())


def now():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


class BuildFailure(RuntimeError):
    """A Lean diagnostic, as opposed to a resource or integrity failure."""


if sys.platform == "win32":
    class Memory(ct.Structure):
        _fields_ = [("length", ct.c_ulong), ("load", ct.c_ulong)] + [
            (k, ct.c_ulonglong) for k in ("total", "available", "page", "pageAvail",
                                          "virtual", "virtualAvail", "extra")]
    kernel = ct.WinDLL("kernel32", use_last_error=True)
    kernel.SetProcessWorkingSetSizeEx.argtypes = [ct.c_void_p, ct.c_size_t, ct.c_size_t, ct.c_ulong]

    def memory():
        m = Memory()
        m.length = ct.sizeof(m)
        if not kernel.GlobalMemoryStatusEx(ct.byref(m)):
            raise ct.WinError(ct.get_last_error())
        return m.total, m.available

    def limit(p, budget):
        if not kernel.SetProcessWorkingSetSizeEx(int(p._handle), 32 << 20, budget, 4):
            raise ct.WinError(ct.get_last_error())

    def lock(f):
        import msvcrt
        msvcrt.locking(f.fileno(), msvcrt.LK_NBLCK, 1)
else:
    def memory():
        info = dict(re.findall(r"^(\w+):\s+(\d+)", Path("/proc/meminfo").read_text(), re.M))
        return int(info["MemTotal"]) * 1024, int(info["MemAvailable"]) * 1024

    def limit(p, budget):
        pass  # -M is enforced by Lean on all platforms

    def lock(f):
        import fcntl
        fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)


def command(*cmd, cwd=ROOT):
    return sp.check_output(cmd, cwd=cwd, encoding="utf-8").strip()


def checked_env(packages, target, log, mib):
    pin = (ROOT / "lean-toolchain").read_text().strip()
    exe = command("elan", "which", "lean")
    ver = command(exe, "--version")
    if f"version {pin.split(':v')[-1]}," not in ver:
        raise ValueError(f"Expected {pin}, saw {ver}")
    log(f"{ver}\nflags=-j 1 -M 4000 windows_working_set_limit={mib}MiB guard=78%")
    manifest = (ROOT / "lake-manifest.json").read_bytes()
    libs = [str(target)]
    for spec in json.loads(manifest)["packages"]:
        name = spec["name"].strip("«»")
        dep = packages / name
        rev = command("git", "rev-parse", "HEAD", cwd=dep)
        if rev != spec["rev"] or command("git", "--no-optional-locks", "status", "--porcelain", "-uno", cwd=dep):
            raise ValueError(f"{name} differs from {spec['rev']}")
        log(f"pin {name} {rev}")
        lib = dep / ".lake/build/lib/lean"
        if lib.is_dir():
            libs.append(str(lib))
    return exe, dict(os.environ, LEAN_PATH=os.pathsep.join(libs), LEAN_NUM_THREADS="1"), digest(manifest + ver.encode())


def module_names():
    # Sort strings, not host-specific Path objects, for a portable transcript.
    return sorted(p.stem for p in (ROOT / "BRW").glob("*.lean"))


def build_plan(packages, names):
    order = {}
    busy = set()

    def visit(name):
        if name in order:
            return
        if name in busy:
            raise ValueError("cyclic import: " + name)
        busy.add(name)
        folder = ROOT
        rel = Path(*name.split(".")).with_suffix(".lean")
        src = (folder / rel).read_bytes()
        parents = list(dict.fromkeys(IMPORT.findall(src.decode("utf-8-sig"))))
        for par in parents:
            visit(par)
        order[name] = folder, rel, digest(src), parents
        busy.remove(name)

    for mod in names:
        visit(mod if mod in {"Challenge", "Solution", "BRW"} or "." in mod else "BRW." + mod)
    return order


def run(cmd, folder, env, log, budget):
    total, free = memory()
    if free < 0.23 * total + budget:
        log("Waiting for sufficient physical memory before starting Lean")
        while free < 0.23 * total + budget:
            time.sleep(15)
            total, free = memory()
    start = time.monotonic()
    peak = 0.0
    with sp.Popen(cmd, cwd=folder, env=env, stdout=sp.PIPE, stderr=sp.STDOUT) as p:
        try:
            limit(p, budget)
            while True:
                _, free = memory()
                peak = max(peak, 100 * (1 - free / total))
                if peak >= 78:
                    raise RuntimeError(f"Memory guard reached at {peak:.2f}%")
                try:
                    out, _ = p.communicate(timeout=0.18)
                    break
                except sp.TimeoutExpired:
                    continue
        finally:
            if p.poll() is None:
                p.kill()
                p.communicate()
    diag = out.decode("utf-8", errors="replace").rstrip()
    if diag:
        log(diag, verbose=p.returncode != 0)
    log(f"exit={p.returncode} seconds={time.monotonic()-start:.2f} max_system_pct={peak:.2f}")
    admissions = len(re.findall(r"\bdeclaration uses .sorry.", diag))
    expected = 2 if cmd[-1] == "Challenge.lean" else 0
    if p.returncode or admissions != expected or re.search(r"^.*: error[:(]", diag, re.M):
        raise BuildFailure(f"Lean failed for {cmd[-1]}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packages", type=Path, default=os.getenv("BRW_PACKAGES", ROOT / ".lake/packages"))
    parser.add_argument("--out", type=Path, default=ROOT / "build/lean")
    parser.add_argument("--logs", type=Path, default=ROOT / "build/logs")
    parser.add_argument("--all", action="store_true", help="Check all BRW modules, named modules first")
    parser.add_argument("--force", action="store_true", help="Recompile named modules")
    parser.add_argument("--resident-mib", type=int, default=3840,
                        help="Per-process Windows working set limit in MiB (512–6144)")
    parser.add_argument("--keep-going", action="store_true",
                        help="Still check independent modules after Lean diagnostics")
    parser.add_argument("--plan", action="store_true", help="List the build order and stop")
    parser.add_argument("modules", nargs="*")
    a = parser.parse_args()
    if not a.modules and not a.all:
        parser.error("specify --all or a module basename")
    if not 512 <= a.resident_mib <= 6144:
        parser.error("working set must be between 512 and 6144 MiB")
    names = a.modules + (module_names() if a.all else [])
    if not all(part.isidentifier() for name in names for part in name.split(".")):
        parser.error("use BRW basenames or dotted module names")
    packages = a.packages.resolve(strict=not a.plan)
    jobs = build_plan(packages, names)
    if a.plan:
        print("\n".join(jobs))
        return
    out = a.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    a.logs.mkdir(parents=True, exist_ok=True)
    (ROOT / "build").mkdir(exist_ok=True)
    stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S-%fZ")
    logfile = a.logs / f"{stamp}.log"
    print(logfile, flush=True)
    with (ROOT / "build/serial.lock").open("a+b") as f, logfile.open("x", encoding="utf-8", newline="\n") as stream:
        lock(f)

        def log(message, verbose=True):
            print(message, file=stream, flush=True)
            if verbose:
                print(message, flush=True)

        log(f"start={now()} modules={len(jobs)} all={a.all} targets={','.join(a.modules)}")
        exe, env, key = checked_env(packages, out, log, a.resident_mib)
        keys = {}
        failed, blocked = [], set()
        built = 0
        for i, (mod, (folder, rel, sha, parents)) in enumerate(jobs.items(), 1):
            if (ROOT / "build/stop-after-module").exists():
                raise SystemExit("Stopped at a module boundary. Remove build/stop-after-module to resume.")
            if any(p not in keys for p in parents):
                blocked.add(mod)
                log(f"[{i}/{len(jobs)}] {mod} blocked by failed import")
                continue
            obj = out / rel.with_suffix(".olean")
            tag = obj.with_suffix(".verified")
            signature = digest((key + sha + "".join(keys[p] for p in parents)).encode())
            path = folder / rel
            if digest(path.read_bytes()) != sha:
                raise RuntimeError(f"{mod} changed after planning")
            prefix = f"[{i}/{len(jobs)}] {mod} sha256={sha}"
            try:
                valid = tag.is_file() and tag.read_text() == signature + artifacts(obj)
            except FileNotFoundError:
                valid = False
            forced = a.force and (mod in a.modules or mod.removeprefix("BRW.") in a.modules)
            if valid and not forced:
                log(prefix + " cached", verbose=False)
            else:
                obj.parent.mkdir(parents=True, exist_ok=True)
                log(prefix + " compile")
                try:
                    run([exe, "-j", "1", "-M", "4000", "-o", str(obj), rel.as_posix()],
                        folder, env, log, a.resident_mib << 20)
                except BuildFailure:
                    if not a.keep_going:
                        raise
                    failed.append(mod)
                    continue
                if digest(path.read_bytes()) != sha:
                    raise RuntimeError(f"{mod} changed during compilation")
                tag.write_text(signature + artifacts(obj))
                built += 1
            keys[mod] = signature
        if failed:
            log(f"END {now()} failed={len(failed)} blocked={len(blocked)} exit=1")
            raise BuildFailure("Lean diagnostics in " + ", ".join(failed))
        for folder, rel, sha, _ in jobs.values():
            if digest((folder / rel).read_bytes()) != sha:
                raise RuntimeError(f"{rel} changed before verification finished")
        log(f"END {now()} BRW={sum(k.startswith('BRW.') for k in jobs)} total={len(jobs)} "
            f"compiled={built} cached={len(jobs)-built} failed=0 exit=0")


if __name__ == "__main__":
    main()
