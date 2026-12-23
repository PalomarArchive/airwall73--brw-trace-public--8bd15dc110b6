"""Check copied sources and licence files against pinned upstream Git blob IDs.

Use --lattice-probability and --branching-process for independent comparison
with existing full local clones. No fetching, checkout or working-tree edits.
"""
import argparse
from hashlib import sha1
from pathlib import Path
import re
import subprocess

from serial import ROOT
from serial_evidence import require

PINS = {
    "BranchingProcess": "35e78969d036b4f663fc9a96d8c22750834a6ac4",
    "LatticeProb": "4813e841be22ce80bb1ad2d24ba606a63eb98b8a",
}
NOTICE = b"module\n\n-- Modified for this project to use Lean modules. See LatticeProb/README.md.\n"
RECORD = ROOT.parent / "evidence/upstream.tsv"


def original(path):
    data = path.read_bytes()
    if path.suffix == ".lean" and path.is_relative_to(ROOT / "LatticeProb"):
        require(data.startswith(NOTICE), f"Missing port notice {path}")
        data = data.removeprefix(NOTICE)
        data = re.sub(b"^public import ", b"import ", data, flags=re.M)
        data = data.replace(b"\n@[expose] public section\n", b"", 1)
    return data


def upstream_git_ids(clone, revision):
    output = subprocess.check_output(["git", "--no-optional-locks", "-C", str(clone),
                                      "ls-tree", "-rz", "--full-tree", revision])
    return {name.decode(): info.split()[2].decode()
            for row in output.rstrip(b"\0").split(b"\0") for info, name in [row.split(b"\t", 1)]}


def check(clones, write=None):
    rows = ["project\trevision\tpath\tupstream_git_blob"]
    for module, revision in PINS.items():
        folder = ROOT / module
        ids = upstream_git_ids(clones[module], revision) if clones[module] else None
        copies = sorted(folder.rglob("*.lean"), key=lambda p: p.as_posix())
        print(module, revision, len(copies), "Lean files", "checked against Git" if ids else "offline")
        for name in ("LICENSE", "NOTICE"):
            if (folder / name).exists():
                copies.append(folder / name)
        for path in copies:
            data = original(path)
            # Git's object identifier for a file includes the blob header.
            oid = sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
            source = path.relative_to(ROOT).as_posix() if path.suffix == ".lean" else path.name
            if ids is not None:
                require(ids.get(source) == oid, f"Changed upstream source {module}/{source}")
            rows.append(f"{module}\t{revision}\t{source}\t{oid}")
    result = "\n".join(rows) + "\n"
    if write:
        with write.open("x", encoding="utf-8", newline="\n") as out:
            out.write(result)
    else:
        require(RECORD.read_text(encoding="utf-8") == result, "Upstream file inventory or content differs")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lattice-probability", type=Path)
    parser.add_argument("--branching-process", type=Path)
    parser.add_argument("--write", type=Path, help="Save a new record after checking both upstream commits")
    args = parser.parse_args()
    clones = {"BranchingProcess": args.branching_process, "LatticeProb": args.lattice_probability}
    if args.write and not all(clones.values()):
        parser.error("--write requires both upstream clones")
    check(clones, args.write)


if __name__ == "__main__":
    main()
