"""Check preservation of the exported BRW development across the module port.

The optional --baseline names an existing, pre-port commit of the local staging
repository. Readers of the standalone snapshot can recompute the normalized
digest without access to that commit. This checks source identity modulo the
listed edits. It does not establish mathematical equivalence on its own.
"""
import argparse
from collections import Counter
from hashlib import sha256
import io
import json
from pathlib import Path
import re
import tarfile

from preflight import git, REPO
from serial_evidence import require

RECORD = REPO / "evidence/port.json"
ADDED = {"RegistryModel", "RegistryNetwork"}
AUDIT = {"MergedVerifier", "MergedRoutes", "MergedAudit"}
HEADER = re.compile(r"^(?:(?:public|meta) )*import (?:all )?[\w.]+$|^module$|^@\[expose\] public section$|^public (?:meta )?section$", re.M)
OPEN = re.compile(r"^open (?:private [\w\s.']+?\bfrom\s+[\w.]+|[\w.]+ \([\w\s.']+\))(?: in)?[ \t]*$", re.M)
PRIVATE = re.compile(r"^(@\[[^\]\n]+\] )?private (?=(?:noncomputable )?(?:def|abbrev|theorem|lemma|structure|class|inductive|instance) )", re.M)
IMPORT_ALIAS = re.compile(
    r'^(local macro "[a-zA-Z]+%" n:ident : term =>) do\n'
    r"  let decl := (`BRW[.\w]+ \+\+ n\.getId(?:\.eraseMacroScopes)?)\n"
    r"  let hidden := Lean\.mkPrivateNameCore (`BRW\.\w+) decl\n"
    r"  return Lean\.mkIdent \(if ← Lean\.Macro\.hasDecl decl then decl else hidden\)$", re.M)


def read_export(revision):
    commit = git("rev-parse", "--verify", "--end-of-options", revision + "^{commit}").decode().strip()
    data = git("archive", "--format=tar", commit, "--", "lean")
    sources = {}
    with tarfile.open(fileobj=io.BytesIO(data)) as tar:
        for item in tar:
            if not item.name.endswith(".lean") or not item.isfile():
                continue
            name = "UnitEdgeTest" if item.name == "lean/Test/Use.lean" else Path(item.name).stem
            require(name not in sources, "Duplicate module " + name)
            sources[name] = tar.extractfile(item).read().decode("utf-8-sig").replace("\r\n", "\n")
    return sources


def normalize(name, text):
    # Never match inside an indented proof. Do not normalize mathematical
    # expressions, string literals, tactic scripts, hypotheses or conclusions.
    text = text.replace("\r\n", "\n")
    text = OPEN.sub("", HEADER.sub("", text))
    text = PRIVATE.sub(r"\1", text)
    if name == "MergedMain":
        text = re.sub(r"^(namespace|end) Construction$", "", text, flags=re.M)
    if name == "ProofCutIntensity":
        text = text.replace("def Coding.terminalCoordinates :", "def terminalCoordinates :")
        text = text.replace("abbrev Coding.Bond :=", "abbrev Bond :=")
    if name == "RecurrenceNamedCut":
        text = text.replace("abbrev Coding.slotOf (", "abbrev slotOf (")
    if name == "ProofOrdinaryRadiusTail":
        text = text.replace("def Radius.childSample (", "def childSample (")
        text = text.replace("theorem Radius.position_cons (", "theorem position_cons (")
    if name == "TransienceOfZhu":
        text = text.replace("open Cut\nopen Five hiding ordinarySpatialLaw terminalCoordinates",
                            "open Cut Five")
    if name == "MergedBoxFibre":
        text = text.replace("open Cut hiding Sample\nopen Five BRW.Merged.Star",
                            "open Cut Five BRW.Merged.Star")
    if name in {"ProofGluingReconstruction", "ProofGluingIdentifications"}:
        # Restore the pre-port form of ten local name resolvers, preserving
        # each macro, module, namespace, suffix and all call sites.
        text = IMPORT_ALIAS.sub(r"\1\n  return Lean.mkIdent\n    (Lean.mkPrivateNameCore \3\n      (\2))", text)
    if name == "Tree":
        text = text.replace("marked Kesten tree of §1 of `critical_brw.tex`.", "marked Kesten tree of Dec23 §1.1.")
    if name == "UnitEdgeTest":
        text = text[text.index("namespace Test"):]
    if name == "FinalAudit":
        text = text[text.index("-- The original development"):]
    return "\n".join(line for line in text.split("\n") if line.strip())


def fingerprint(data):
    return sha256(json.dumps(data, sort_keys=True, ensure_ascii=False).encode()).hexdigest()


def compare(current, initial):
    require(set(initial) == set(current) - ADDED, "Unexpected migration inventory")
    for name in sorted(initial):
        if name in AUDIT:
            require(not re.search(r"^(?:private )?(theorem|lemma|example)\b", initial[name], re.M), name)
            continue
        if normalize(name, current[name]) != normalize(name, initial[name]):
            raise ValueError("Check changes to " + name)
    old_prints = Counter(re.findall(r"^#print axioms (.+)$", initial["MergedAudit"], re.M))
    new_prints = Counter(re.findall(r"^#print axioms (.+)$", current["MergedAudit"], re.M))
    require(not (old_prints - new_prints), "Removed queries from the declaration ledger")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", help="Pre-port commit in this local repository")
    parser.add_argument("--write", type=Path, help="Write a fresh record after comparing with --baseline")
    args = parser.parse_args()
    if args.write and not args.baseline:
        parser.error("--write requires --baseline")
    current = {p.stem: p.read_text(encoding="utf-8") for p in (REPO / "lean/BRW").glob("*.lean")}
    checked = {n: normalize(n, s) for n, s in current.items() if n not in ADDED | AUDIT}
    if args.baseline:
        initial = read_export(args.baseline)
        compare(current, initial)
    data = {"preserved_modules": len(checked), "normalized_sha256": fingerprint(checked),
            "audit_modules_reviewed_separately": sorted(AUDIT), "new_interface_modules": sorted(ADDED)}
    if args.write:
        with args.write.open("x", encoding="utf-8", newline="\n") as out:
            print(json.dumps(data, indent=2), file=out)
    else:
        require(data == json.loads(RECORD.read_bytes()), "Normalized source differs from port record")
    print("Preserved module digest", len(checked), data["normalized_sha256"])


if __name__ == "__main__":
    main()
