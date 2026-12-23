"""Reproduce the local comparison using the pinned Lean installation.

Use only for trusted inputs. This local diagnostic uses the bundled Comparator
without bwrap and cannot attest to Palomar's sandbox, external checker versions,
resource limits, editorial decisions or publication status.
"""
import argparse
from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import secrets
import sys

from guard import guarded, local_env
from serial import ROOT, artifacts, build_plan, checked_env, digest, lock
from serial_evidence import require

# Lake.CLI.Check.primitiveTargets for the pinned Lean v4.35.0-rc2.
PRIMITIVES = """Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq
Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam""".split()


def export_targets(cfg):
    axioms = cfg["permitted_axioms"]
    builtins = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"] if "Quot.sound" in axioms else []
    return builtins + cfg["theorem_names"] + axioms + PRIMITIVES + cfg.get("definition_names", [])


def file_hash(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def inspect_export(path, wanted, allowed):
    """Read names and declarations from the pinned 3.1 export without loading all expressions."""
    prefixes = {""}
    for name in [*wanted, *allowed]:
        parts = name.split(".")
        prefixes.update(".".join(parts[:i + 1]) for i in range(len(parts)))
    names, targets, axioms = {0: ""}, set(), set()
    with path.open("rb") as f:
        meta = json.loads(f.readline())["meta"]
        require(meta["format"]["version"] == "3.1.0", "Check export format before replay")
        for line in f:
            if line.startswith(b'{"in":'):
                row = json.loads(line)
                piece = row.get("str")
                if piece and piece["pre"] in names:
                    prefix = names[piece["pre"]]
                    full = (prefix + "." if prefix else "") + piece["str"]
                    if full in prefixes:
                        names[row["in"]] = full
            elif line.startswith(b'{"thm":'):
                name = names.get(json.loads(line)["thm"]["name"])
                if name in wanted:
                    targets.add(name)
            elif line.startswith(b'{"axiom":'):
                value = json.loads(line)["axiom"]
                name = names.get(value["name"])
                require(name in allowed and not value["isUnsafe"], "Unexpected axiom " + str(value))
                axioms.add(name)
    require(targets == set(wanted), f"Missing export targets {set(wanted) - targets}")
    return dict(bytes=path.stat().st_size, sha256=file_hash(path), meta=meta,
                theorems=sorted(targets), axioms=sorted(axioms))


def source_record():
    plan = build_plan(None, ["Solution"])
    require("Challenge" not in plan, "Statement imported by solution")
    data = {rel.as_posix(): sha for _, rel, sha, _ in plan.values()}
    for name in ("Challenge.lean", "comparator.json", "lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        data[name] = file_hash(ROOT / name)
    return digest(json.dumps(data, sort_keys=True).encode())


def check_serial(out, key):
    keys = {}
    for mod, (_, rel, sha, parents) in build_plan(None, ["Solution"]).items():
        obj = out / rel.with_suffix(".olean")
        keys[mod] = digest((key + sha + "".join(keys[p] for p in parents)).encode())
        require(obj.with_suffix(".verified").read_text() == keys[mod] + artifacts(obj),
                "Rebuild stale module " + mod)


class Replay:
    def __init__(self, args):
        self.args = args
        stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S-%fZ")
        self.work = ROOT / "build/replay" / stamp
        self.work.mkdir(parents=True)
        print(self.work, flush=True)
        packages = ROOT / ".lake/packages"
        out = ROOT / (".lake/build/lib/lean" if args.lake else "build/lean")
        log = []
        exe, paths, key = checked_env(packages, out, log.append, args.memory_mib)
        if not args.lake and not args.statement_only:
            check_serial(out, key)
        self.bin = Path(exe).parent
        self.env = local_env(self.work / "tmp", self.bin)
        self.env["LEAN_PATH"] = paths["LEAN_PATH"]
        self.cfg = json.loads((ROOT / "comparator.json").read_bytes())
        self.cfg["challenge_module"] = "Canonical" + secrets.token_hex(12) + ".Challenge"
        self.targets = export_targets(self.cfg)
        self.config = self.work / "comparison.json"
        self.config.write_text(json.dumps(self.cfg), encoding="utf-8")
        self.phases = {}
        self.data = dict(toolchain=log[0].splitlines()[0], source_sha256=source_record(),
                         built_by="Lake" if args.lake else "serial.py",
                         resident_limit_mib=args.memory_mib, con_ron_jobs=1,
                         sandbox=False, theorem_names=self.cfg["theorem_names"],
                         permitted_axioms=self.cfg["permitted_axioms"],
                         challenge_alias=self.cfg["challenge_module"],
                         export_targets=self.targets, phases=self.phases)
        programs = ("lean", "lake", "leanexport", "leanchecker", "con-ron", "nanoda_bin")
        self.data["executable_sha256"] = {n: file_hash(self.program(n)) for n in programs
                                          if self.program(n).is_file()}
        self.canonical = self.work / "canonical"
        prefix = self.bin.parent
        self.roots = {"core": prefix}
        for spec in json.loads((ROOT / "lake-manifest.json").read_bytes())["packages"]:
            name = spec["name"].strip("«»")
            self.roots[name] = (packages / name).resolve()
        # There is deliberately no project .olean directory on the Challenge path.
        libs = [prefix / "lib/lean"] + [p / ".lake/build/lib/lean" for k, p in self.roots.items() if k != "core"]
        self.trusted = dict(self.env,
            LEAN_PATH=os.pathsep.join(str(p) for p in libs if p.is_dir()),
            LEAN_SRC_PATH=os.pathsep.join(str(p) for p in [
                ROOT, *list(self.roots.values())[1:], prefix / "src/lean", prefix / "src/lean/lake"]))

    def program(self, name):
        return self.bin / (name + (".exe" if sys.platform == "win32" else ""))

    def stage(self, label, args, *, env=None, stdout=None, mib=None):
        print(label, flush=True)
        path = self.work / (label + ".log")
        with path.open("xb") as stream:
            result = guarded([self.program(args[0]), *args[1:]], env or self.env,
                             budget_mib=mib or self.args.memory_mib, output=stdout or stream,
                             merge=stdout is None)
            extra = result.pop("output")
            if extra:
                stream.write(extra.encode())
        log = path.read_text(encoding="utf-8", errors="replace")
        self.phases[label] = result
        print(result, flush=True)
        if result["exit"]:
            print(log[-3000:], file=sys.stderr)
            raise RuntimeError(f"{label} failed")
        return log

    def export(self, label, module, env):
        path = self.work / (label + ".ndjson")
        with path.open("xb") as f:
            self.stage("export-" + label, ["leanexport", module, "--", *self.targets], env=env, stdout=f)
        allowed = set(self.cfg["permitted_axioms"])
        if label == "challenge":
            allowed.add("sorryAx")
        self.data[label] = inspect_export(path, self.cfg["theorem_names"], allowed)
        return path

    def statement(self):
        compiled = self.canonical.joinpath(*self.cfg["challenge_module"].split(".")).with_suffix(".olean")
        compiled.parent.mkdir(parents=True)
        log = self.stage("compile-challenge", ["lean", "-j", "1", "-M", "4000", "-o",
                         compiled, "Challenge.lean"], env=self.trusted, mib=3840)
        require(len(re.findall(r"declaration uses .sorry.", log)) == len(self.cfg["theorem_names"]),
                "Unexpected statement diagnostics")
        sources = self.stage("source-deps", ["lean", "--src-deps", str(ROOT / "Challenge.lean")],
                             env=self.trusted, mib=3840)
        packages = Counter()
        for line in set(sources.splitlines()):
            if not line.strip():
                continue
            src = Path(line.strip()).resolve(strict=True)
            require(src.suffix == ".lean", "Unexpected source dependency")
            pkg = next((k for k, path in self.roots.items() if src.is_relative_to(path)), None)
            require(pkg is not None, "Nonstandard dependency of Challenge " + str(src))
            packages[pkg] += 1
        require("mathlib" in packages, "Expected Mathlib in the statement")
        print("source dependencies", packages, flush=True)
        self.data["challenge_dependencies"] = dict(sorted(packages.items()))
        env = dict(self.trusted, LEAN_PATH=str(self.canonical) + os.pathsep + self.trusted["LEAN_PATH"])
        return self.export("challenge", self.cfg["challenge_module"], env)

    def run(self):
        challenge = self.statement()
        if self.args.statement_only:
            return
        solution = self.export("solution", self.cfg["solution_module"], self.env)
        log = self.stage("comparator", ["lake", "comparator", "--inadvisably-no-sandbox",
            "--config=" + str(self.config), "--challenge-from-export=" + str(challenge),
            "--solution-from-export=" + str(solution)])
        require("Your solution is okay!" in log and "Lean default kernel accepts the solution" in log,
                "Missing positive Comparator or Lean verdict")
        self.phases["comparator"]["verdict"] = "\n".join(re.findall(
            r"Your solution is okay!|Lean default kernel accepts the solution", log))
        log = self.stage("con-ron", ["con-ron", "--jobs=1", "--verified", "--progress=2000", solution])
        verdict = re.search(r"con-ron: accepted [0-9]+ declarations \(--verified\)", log)
        require(verdict, "Missing verified con-ron verdict")
        self.phases["con-ron"]["verdict"] = verdict[0]
        self.phases["con-ron"]["mode"] = "verified"
        if self.program("nanoda_bin").is_file():
            config = self.work / "nanoda.json"
            config.write_text(json.dumps(dict(use_stdin=False, export_file_path=str(solution),
                permitted_axioms=self.cfg["permitted_axioms"], unpermitted_axiom_hard_error=False,
                num_threads=1, nat_extension=True, string_extension=True)), encoding="utf-8")
            self.stage("nanoda", ["nanoda_bin", config])

    def write(self, name):
        require(source_record() == self.data["source_sha256"], "Source changed during replay")
        with (self.work / name).open("x", encoding="utf-8", newline="\n") as f:
            print(json.dumps(self.data, ensure_ascii=False, indent=2), file=f)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--local-no-sandbox", action="store_true", required=True,
                   help="Only on trusted input. Palomar runs its own isolated verification.")
    p.add_argument("--lake", action="store_true", help="Use a freshly completed Lake build of Solution")
    p.add_argument("--statement-only", action="store_true", help="Only compile and export Challenge")
    p.add_argument("--memory-mib", type=int, default=6144, help="Windows working set cap per process")
    args = p.parse_args()
    if not 1024 <= args.memory_mib <= 12288:
        p.error("Memory budget must be between 1024 and 12288 MiB")
    (ROOT / "build").mkdir(exist_ok=True)
    with (ROOT / "build/serial.lock").open("a+b") as f:
        lock(f)
        replay = Replay(args)
        try:
            replay.run()
        except Exception:
            replay.write("incomplete.json")
            raise
        replay.write("statement.json" if args.statement_only else "replay.json")


if __name__ == "__main__":
    main()
