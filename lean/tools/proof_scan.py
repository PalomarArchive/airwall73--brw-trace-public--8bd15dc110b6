"""Check proof sources in the serial import graph, including the two vendored libraries.

A supplemental lexical test. The independent Lean check of imported constants and
their transitive axioms lives in BRW.MergedVerifier.
"""
import argparse
from collections import Counter
from pathlib import Path
import re

from serial import ROOT, build_plan, module_names


BANNED = ("sorry", "admit", "axiom", "axioms", "native_decide", "unsafe", "opaque", "extern",
          "implemented_by", "partial", "sorryAx", "ofReduceBool", "ofReduceNat", "trustCompiler")
FORBIDDEN = re.compile(r"\b(" + "|".join(BANNED) + r")\b")
DELIM = re.compile(r'/-|--[^\n]*|"(?:[^"\\]|\\.)*"')
COMMENT = re.compile(r"/-|-/")


def source_code(text):
    """Ignore nested block comments, line comments and ordinary string literals.

    Preserve line numbers and separate adjacent tokens.
    """
    i, parts = 0, []
    while m := DELIM.search(text, i):
        parts.append(text[i:m.start()])
        i = m.end()
        if m[0] == "/-":
            depth = 1
            while depth:
                t = COMMENT.search(text, i)
                if not t:
                    raise ValueError(f"unclosed block comment at offset {m.start()}")
                depth += 1 if t[0] == "/-" else -1
                i = t.end()
        parts.append(" " + "\n" * text.count("\n", m.start(), i))
    parts.append(text[i:])
    return "".join(parts)


def hits(text):
    # The plural keyword here is a query, never a declaration.
    code = re.sub(r"#print\s+axioms\b", "#query", source_code(text))
    return [(code.count("\n", 0, m.start()) + 1, m[0]) for m in FORBIDDEN.finditer(code)]


def scan(packages=None):
    plan = build_plan(packages, module_names())
    if set(plan) != set(build_plan(packages, ["MergedAudit"])):
        raise ValueError("MergedAudit does not import all modules")
    if "Challenge" in plan or "Solution" not in plan:
        raise ValueError("Keep the two statement placeholders out of the proof closure")
    sources = {p.relative_to(ROOT) for d in ("BRW", "LatticeProb", "BranchingProcess")
               for p in (ROOT / d).rglob("*.lean")}
    sources.add(Path("Solution.lean"))
    if sources != {rel for _, rel, _, _ in plan.values()}:
        raise ValueError("Unscanned proof source")
    if set((ROOT / "BRW").rglob("*.lean")) != {ROOT / "BRW" / (s + ".lean") for s in module_names()}:
        raise ValueError("Unexpected nested modules")
    count, issues = Counter(), []
    for mod, (folder, rel, _, _) in plan.items():
        count[mod.split(".")[0]] += 1
        for line, word in hits((folder / rel).read_text(encoding="utf-8-sig")):
            issues.append(f"{mod} line={line} word={word}")
    print("modules", len(plan), *(f"{k}={v}" for k, v in sorted(count.items())))
    print("forbidden", " ".join(BANNED))
    for issue in issues:
        print(issue)
    print("hits", len(issues))
    if issues:
        raise SystemExit(1)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packages", type=Path, help="Accepted for compatibility with the build driver")
    scan(parser.parse_args().packages)
