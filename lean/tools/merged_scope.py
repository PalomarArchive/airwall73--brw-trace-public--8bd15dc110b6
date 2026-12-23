"""Cross-check the active Dec23 theorem and equation counters against the PDF."""
import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parents[2]
PAPER = ROOT / "paper/critical_brw_merged-Dec23"
TEX = PAPER.with_suffix(".tex")
PDF = PAPER.with_suffix(".pdf")
KINDS = {"lemma": "引理", "theorem": "定理", "proposition": "命题"}
LABELLED = re.compile(r"\\begin\{(lemma|theorem|proposition|equation)\}"
                      r"(?:\[[^\]]+\])?\\label\{([^}]+)\}")


def require(cond, detail):
    if not cond:
        raise ValueError(detail)


def source_rows(src):
    require(src.count(r"\iffalse") == 1 and r"\else" not in src.split(r"\iffalse")[1],
            "Expected one disabled appendix and no alternative")
    start = src.index(r"\iffalse")
    stop = start + re.search(r"^[ \t]*\\fi\s*$", src[start:], re.M).start()
    disabled = src[start:stop]
    require(r"\label{sec:quick}" in disabled and r"\label{eq:higher}" in disabled
            and r"\label{eq:quick}" in disabled and not re.search(r"\\if", disabled[8:]),
            "Unexpected appendix guard")
    require(r"\begin{equation}" not in src[stop:] and r"\section{" not in src[stop:],
            "Unexpected body after appendix")
    for directive in (r"\newtheorem{theorem}{Theorem}[section]",
                      r"\newtheorem{proposition}[theorem]{Proposition}",
                      r"\newtheorem{lemma}[theorem]{Lemma}",
                      r"\numberwithin{equation}{section}"):
        require(directive in src[:start], directive)
    section = number = equation = 0
    for lineno, ln in enumerate(src[:start].splitlines(), 1):
        ln = re.split(r"(?<!\\)%", ln, maxsplit=1)[0]
        if r"\section{" in ln:
            section += 1
            number = equation = 0
        require(not re.search(r"\\begin\{(align|gather|multline)\}|\\tag\{|"
                              r"\\setcounter\{(section|equation|theorem)\}", ln), ln)
        if not re.search(r"\\begin\{(lemma|theorem|proposition|equation)\}", ln):
            continue
        match = LABELLED.search(ln)
        require(match, "Unrecognized numbered statement " + ln)
        kind, label = match.groups()
        if kind == "equation":
            equation += 1
            idx = equation
        else:
            number += 1
            idx = number
        yield kind, f"{section}.{idx}", lineno, label
    require(section == 8, "Section count changed")


def inventory(matches):
    b = chr(96)
    out = ["# Dec23 合并稿的正文编号", "",
           "本表按[论文 PDF](../paper/" + PDF.name + ")的页码和 [TeX](../paper/" + TEX.name +
           ") 的行号排序。定理、命题和引理在每节共用计数器，带括号的公式单独编号。",
           "正文共 8 节，含 2 个定理、5 个命题、12 个引理和 34 个编号公式。"
           "停用的轻尾附录及其中两个公式未计入。", "",
           "右栏列出每项的第一条 Lean 声明。完整论证和其余声明见[逐条核对表](MERGED-MAP.md)。"
           "页码与行号仅表示正文范围，证明检查见[验证记录](VERIFICATION-MERGED.md)。",
           "文件摘要、编号和页码见[核对输出](../evidence/scope.tsv)。", "",
           "|编号|页|TeX 行|标号|源码与首条声明|", "|---|---:|---:|---|---|"]
    ledger = (ROOT / "docs/MERGED-MAP.md").read_text(encoding="utf-8").splitlines()
    for kind, n, page, row, label in matches:
        title = f"({n})" if kind == "equation" else f"{KINDS[kind]} {n}"
        prefix = f"|{title}|{row}|{label}|"
        selected = [s for s in ledger if s.startswith(prefix)]
        require(len(selected) == 1, f"Missing or duplicated ledger entry for {label}")
        first = selected[0].split("|")[5].split(b)[1]
        out.append(f"|{title}|{page}|{row}|{label}|[TeX](../paper/{TEX.name}#L{row}) · "
                   f"{b}BRW.{first}{b}|")
    return "\n".join(out) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sync", action="store_true", help="Regenerate the numbered Markdown inventory")
    parser.add_argument("--check-record", action="store_true", help="Compare with the archived scope.tsv")
    args = parser.parse_args()
    source = TEX.read_text(encoding="utf-8-sig")
    rows = list(source_rows(source))
    kinds = Counter(k for k, *_ in rows)
    require(kinds == dict(lemma=12, theorem=2, proposition=5, equation=34), kinds)
    require(len({row[3] for row in rows}) == len(rows), "Duplicate labels")
    pdf = subprocess.check_output(["pdftotext", "-layout", "-enc", "UTF-8", PDF, "-"]).decode("utf-8")
    pages = [p for p in pdf.split("\f") if p.strip()]
    require(len(pages) == 26 and "Direct projection for lighter offspring tails" not in pdf,
            "Unexpected PDF content")
    eqs = [(n, page) for page, p in enumerate(pages, 1)
           for n in re.findall(r"[ \t]{3,}\((\d+\.\d+)\)[ \t\r]*$", p, re.M)]
    require([n for n, _ in eqs] == [n for k, n, *_ in rows if k == "equation"], eqs)
    path = ROOT / "docs/MERGED-INVENTORY.md"
    matches = []
    for k, n, line, label in rows:
        if k == "equation":
            page = dict(eqs)[n]
        else:
            heading = re.compile(r"^\s*" + k.title() + r"\s+" + re.escape(n) + r"(?:\.| \()", re.M)
            page = next(i for i, p in enumerate(pages, 1) if heading.search(p))
        matches.append((k, n, page, line, label))
    content = inventory(matches)
    if args.sync:
        path.write_text(content, encoding="utf-8", newline="\n")
    require(path.read_text(encoding="utf-8") == content, "Inventory differs, check and use --sync")
    out = ["TeX normalized LF SHA256 " + sha256(source.encode()).hexdigest(),
           "PDF SHA256 " + sha256(PDF.read_bytes()).hexdigest(), "kind\tnumber\tpage\tline\tlabel",
           *("\t".join(map(str, row)) for row in matches),
           "OK sections=8 numbered=19 equations=34 pages=26 disabled_appendix=excluded"]
    report = "\n".join(out) + "\n"
    if args.check_record:
        require((ROOT / "evidence/scope.tsv").read_text(encoding="utf-8") == report, "Changed scope record")
    print(report, end="")


if __name__ == "__main__":
    main()
