"""Check one local Git tree for the layout and invariants of this submission.

This is a project check, not Palomar's service. Python 3.11+ and PyYAML suffice
without Lean or a populated .lake. By default the committed tree is inspected.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path, PurePosixPath
import posixpath
import re
import subprocess
import tomllib

import yaml

from proof_scan import hits, source_code
from serial import ROOT
from serial_evidence import require


REPO = ROOT.parent
TARGETS = ["BRW.main_merged", "BRW.flow_merged"]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
LICENSE_SHA = "9ba9550ad48438d0836ddab3da480b3b69ffa0aac7b7878b5a0039e7ab429411"
BINARY = (".a", ".bc", ".dll", ".dylib", ".ilean", ".ir", ".ir.sig", ".o", ".obj",
          ".olean", ".olean.private", ".olean.server", ".so", ".trace", ".exe")
LICENSE = re.compile(r"(?:LICEN[CS]E|COPYING|UNLICENSE|OFL)(?:\.(?:md|markdown|txt))?", re.I)
HEX = re.compile(r"[a-f0-9]{40}")


def git(*args, data=None):
    return subprocess.check_output(["git", *args], cwd=REPO, input=data)


def tree(ref):
    """Read blobs, independent of ignored build files and checkout line endings."""
    sha = git("rev-parse", "--verify", "--end-of-options", ref + "^{commit}").decode().strip()
    rows = git("ls-tree", "-rz", "--full-tree", sha).rstrip(b"\x00").split(b"\x00")
    objects = {}
    for row in rows:
        info, path = row.split(b"\t", 1)
        mode, kind, oid = info.split()
        name = path.decode()
        require(mode in (b"100644", b"100755") and kind == b"blob", "Nonregular entry " + name)
        require(not name.lower().endswith(BINARY), "Compiled output " + name)
        require(".lake" not in PurePosixPath(name).parts, "Tracked Lake state " + name)
        objects[name] = oid
    require(len(set(p.casefold() for p in objects)) == len(rows), "Path collision")
    raw = git("cat-file", "--batch", data=b"\n".join(objects.values()) + b"\n")
    out, pos = {}, 0
    for name, oid in objects.items():
        end = raw.index(b"\n", pos)
        found, kind, length = raw[pos:end].split()
        require(found == oid and kind == b"blob", "Missing " + name)
        pos = end + 1 + int(length)
        blob = raw[end + 1:pos]
        require(not blob.startswith(b"version https://git-lfs.github.com/spec/v1"), "LFS " + name)
        require(raw[pos:pos + 1] == b"\n", "Invalid blob " + name)
        out[name] = blob
        pos += 1
    total = sum(map(len, out.values()))
    require(pos == len(raw) and total <= 500 * 1024**2, "Unexpected size")
    print(f"commit={sha} files={len(out)} bytes={total}")
    return out


def unique(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "Duplicate JSON key")
    return obj


class UniqueLoader(yaml.SafeLoader):
    def construct_mapping(self, node, deep=False):
        result = super().construct_mapping(node, deep)
        require(len(result) == len(node.value), "Duplicate YAML key")
        return result


def layout(files, packages):
    for names in (("lakefile.lean", "lakefile.toml"), ("lean-toolchain",), ("lake-manifest.json",),
                  ("Challenge.lean",), ("Solution.lean",), ("comparator.json",), ("formalization.yaml",)):
        actual = [p for p in files if PurePosixPath(p).name in names]
        require(actual == ["lean/" + names[-1]], f"Project layout {actual}")
    require([p for p in files if LICENSE.fullmatch(p)] == ["LICENSE"], "Root licence")
    require(sha256(files["LICENSE"]).hexdigest() == LICENSE_SHA, "Changed CC BY 4.0 legal code")
    for folder in ("BranchingProcess", "LatticeProb"):
        require(b"Apache License" in files[f"lean/{folder}/LICENSE"], "Missing " + folder + " licence")
    require(files["lean/LatticeProb/NOTICE"], "Missing upstream notice")
    lake = tomllib.loads(files["lean/lakefile.toml"].decode())
    require(lake["defaultTargets"] == ["Challenge", "Solution", "BRW"], "Lake default targets")
    libs = {s["name"]: s.get("globs") for s in lake["lean_lib"]}
    require(len(libs) == len(lake["lean_lib"]) and libs == {
        "BRW": ["BRW.+"], "LatticeProb": ["LatticeProb.+"], "BranchingProcess": ["BranchingProcess.+"],
        "Challenge": None, "Solution": None,
    }, "Lake library globs")
    manifest = json.loads(files["lean/lake-manifest.json"], object_pairs_hook=unique)
    pins = {}
    for p in manifest["packages"]:
        name = p["name"].strip("«»")
        require(name not in pins and p["type"] == "git" and HEX.fullmatch(p["rev"]), name)
        require(re.fullmatch(r"https://github\.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", p["url"]), name)
        pins[name] = p["url"], p["rev"]
    req, = lake["require"]
    require(req["name"] == "mathlib" and pins["mathlib"] == (req["git"], req["rev"]), "Mathlib pin")
    toolchain = files["lean/lean-toolchain"].decode().strip()
    require(re.fullmatch(r"leanprover/lean4:v\d+\.\d+\.\d+(?:-rc\d+)?", toolchain), toolchain)
    if packages:
        mathlib = packages / "mathlib"
        require(toolchain == (mathlib / "lean-toolchain").read_text().strip(), "Mathlib toolchain")
        upstream = json.loads((mathlib / "lake-manifest.json").read_bytes())
        nested = {p["name"].strip("«»"): (p["url"], p["rev"]) for p in upstream["packages"]}
        require(pins == {"mathlib": pins["mathlib"], **nested}, "Mathlib transitive pins")
        for name, (_, rev) in pins.items():
            folder = str((packages / name).resolve())
            commit = git("-C", folder, "rev-parse", "HEAD").decode().strip()
            require(rev == commit, "Wrong dependency checkout " + name)
            for root in ("Challenge", "Solution"):
                require(not git("-C", folder, "ls-tree", "-z", "HEAD", "--", root, root + ".lean"),
                        f"Possible module shadowing by {name} at {root}")
    print(f"toolchain={toolchain} dependencies={len(pins)} mathlib={req['rev']}")


def documentation(files):
    """Validate repository-relative file links and line numbers against Git."""
    links, lines, counts = 0, 0, {}
    for name, blob in files.items():
        if not name.endswith(".md"):
            continue
        text = re.sub(r"^```.*?^```[ \t]*$", "", blob.decode(), flags=re.M | re.S)
        for url in re.findall(r"\[[^\]\n]*\]\(([^)\n]+)\)", text):
            if url.startswith(("https://", "http://", "mailto:", "#")):
                continue
            path, _, fragment = url.partition("#")
            target = posixpath.normpath(posixpath.join(posixpath.dirname(name), path))
            require(target in files or any(k.startswith(target + "/") for k in files),
                    f"Broken link {name} -> {url}")
            links += 1
            if line := re.fullmatch(r"L(\d+)", fragment):
                if target not in counts:
                    counts[target] = len(files[target].splitlines())
                require(1 <= int(line[1]) <= counts[target], f"Missing line {name} -> {url}")
                lines += 1
    print(f"local_links={links} line_anchors={lines}")


def statements(files):
    config = json.loads(files["lean/comparator.json"], object_pairs_hook=unique)
    require(set(config) == {"challenge_module", "solution_module", "theorem_names",
                            "definition_names", "permitted_axioms"}, "Comparator fields")
    require(config["challenge_module"] == "Challenge" and config["solution_module"] == "Solution"
            and config["theorem_names"] == TARGETS and not config["definition_names"], "Wrong targets")
    require(set(config["permitted_axioms"]) == AXIOMS, "Wrong axiom set")
    src = {p: b.decode() for p, b in files.items() if p.endswith(".lean")}
    sizes = {p: s.count("\n") + int(not s.endswith("\n")) for p, s in src.items()}
    for p, s in src.items():
        require(p.startswith("lean/") and s.startswith("module\n") and sizes[p] <= 10_000, p)
        words = [word for _, word in hits(s)]
        require(words == (["sorry", "sorry"] if p == "lean/Challenge.lean" else []), f"{p}: {words}")
        origins = set(re.findall(r"^open private [\w\s.']+?\bfrom\s+([\w.]+)", s, re.M))
        origins.update(re.findall(r"Lean\.mkPrivateNameCore\s+`(BRW\.[\w.]+)", s))
        imports = set(re.findall(r"^import all ([\w.]+)", s, re.M))
        require(origins <= imports, f"{p} needs private declarations from {origins - imports}")
    ch = src["lean/Challenge.lean"]
    sol = src["lean/Solution.lean"]
    lines, size = sizes["lean/Challenge.lean"], len(ch.encode())
    require(lines <= 1000 and size <= 100 * 1024, "Oversized statement")
    require(ch.split("@[expose]", 1)[0].strip() == "module\n\npublic import Mathlib", "Challenge imports")
    # Compare the shared source in addition to (not in place of) kernel comparison.
    shared = "namespace BRW.Palomar"
    model = src["lean/BRW/RegistryModel.lean"]
    require(ch[ch.index(shared):ch.index("end BRW.Palomar")].strip() ==
            model[model.index(shared):model.index("end BRW.Palomar")].strip(), "Model drift")
    tree_code = source_code(src["lean/BRW/Tree.lean"])
    excerpts = source_code(ch.split("namespace BRW\n", 1)[1].split("end BRW\n", 1)[0])
    for block in re.split(r"\n\s*\n", excerpts):
        if block.strip():
            require(block.strip() in tree_code, "Changed genealogy " + block[:70])
    for name in TARGETS:
        head = "theorem " + name.removeprefix("BRW.") + " "
        require(ch.count(head) == sol.count(head) == 1, name)
        sig = ch.split(head)[1].split(":= by")[0]
        require(sig == sol.split(head)[1].split(":= by")[0], "Statement mismatch for " + name)
        require(head + sig + ":= by\n  sorry\n" in ch, "Unexpected Challenge proof for " + name)
    largest = max(sizes, key=sizes.get)
    print(f"Lean files={len(src)} max_lines={sizes[largest]} longest={largest}")
    print(f"Challenge lines={lines} bytes={size} placeholders=2 proof_source_hits=0")


def metadata(files):
    blob = files["lean/formalization.yaml"]
    require(0 < len(blob) <= 256 * 1024 and b"TEMPLATE" not in blob, "Metadata size or placeholder")
    info = yaml.load(blob, Loader=UniqueLoader)
    p = info["project"]
    require(info["version"] == "v0.4" and p["license"] == "CC-BY-4.0", "Version or license")
    require(0 < len(p["name"]) <= 300 and 0 < len(p["description"]) <= 10_000, "Project text")
    for key in ("authors", "responsible_maintainers"):
        require(p[key] and all(isinstance(x, str) and x.strip() for x in p[key]), key)
    paper = files["paper/critical_brw_merged-Dec23.tex"].decode()
    source, = info["sources"]
    require(source["type"] == "paper" and source["relationship"] == "formalizes", "Paper source")
    require(source["title"] == p["name"] and "pdftitle={" + p["name"] + "}" in paper, "Title")
    byline = ", ".join(source["authors"][:-1]) + " and " + source["authors"][-1]
    require("pdfauthor={" + byline + "}" in paper and source["authors"] == p["authors"], "Byline")
    require("23 December 2026" in source["location"] and "Revised 23 December 2026" in paper, "Revision")
    require(info["review"]["status"] and all(x["method"] for x in info["automation"]["methods"]),
            "Review or automation disclosure")
    require(info["status"]["sorry_count"] == info["status"]["sorry_in_definitions"] == 0, "Admissions")
    status = info["status"]
    require(set(status["axioms"]) == AXIOMS, "Reported axioms")
    require([s["declaration"] for s in status["main_results"]] == TARGETS, "Reported main results")
    for item in status["main_results"]:
        require(item["file"] == "lean/Solution.lean" and item["comparator_config"] == "lean/comparator.json"
                and item["sorry_count"] == 0 and set(item["axioms"]) == AXIOMS and
                item["literature_dependencies"] == [], "Unexpected main result metadata")
    alignment = info["alignment"]["statements"]
    require([s["lean"] for s in alignment] == TARGETS and
            [s["source"] for s in alignment] == ["Theorem 1.1", "Theorem 1.2"] and
            all(s["module"] == "Solution" for s in alignment), "Metadata alignment")
    print(f"metadata={info['version']} license={p['license']} authors={len(p['authors'])} "
          f"review={info['review']['status']}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("revision", nargs="?", default="HEAD")
    parser.add_argument("--packages", type=Path, help="Also check local Mathlib toolchain and pinned revisions")
    args = parser.parse_args()
    files = tree(args.revision)
    layout(files, args.packages)
    documentation(files)
    statements(files)
    metadata(files)


if __name__ == "__main__":
    main()
