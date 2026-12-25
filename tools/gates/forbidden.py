#!/usr/bin/env python3
"""Static scan of Lean sources (comments and strings stripped). `sorry` allowed only in WIP/ and Challenge.lean."""
import re, sys
from pathlib import Path

LEAN = Path(__file__).resolve().parents[2] / "lean"
WORDS = ["sorry", "admit", "axiom", "native_decide", "implemented_by", "extern", "unsafe", "partial", "opaque",
         "ofReduceBool", "ofReduceNat", "trustCompiler", "skipKernelTC", "run_cmd", "run_tac", "run_meta", "addDecl",
         "macro", "macro_rules", "elab", "elab_rules", "syntax", "csimp", "initialize", "unsafeCast", "sorryAx"]
RX = re.compile(r"(?<![\w.])(?:[\w]+\.)*(" + "|".join(WORDS) + r")(?![\w'])|decide\s*\+native|#eval")


def strip(src: str) -> str:
    out, i, depth = [], 0, 0
    while i < len(src):
        two = src[i:i + 2]
        if two == "/-":
            depth += 1; i += 2
        elif depth and two == "-/":
            depth -= 1; i += 2
        elif depth:
            out.append("\n" if src[i] == "\n" else ""); i += 1
        elif two == "--":
            while i < len(src) and src[i] != "\n":
                i += 1
        elif src[i] == '"':
            i += 1
            while i < len(src) and src[i] != '"':
                out.append("\n" if src[i] == "\n" else "")
                i += 2 if src[i] == "\\" else 1
            i += 1
        else:
            out.append(src[i]); i += 1
    return "".join(out)


def scan(text: str, allow_sorry=False):
    for n, line in enumerate(strip(text).splitlines(), 1):
        for m in RX.finditer(line):
            if not (allow_sorry and m[0] == "sorry"):
                yield n, m[0]


if __name__ == "__main__":
    bad = []
    for f in sorted(LEAN.rglob("*.lean")):
        rel = f.relative_to(LEAN)
        if ".lake" in rel.parts:
            continue
        wip = "WIP" in rel.parts
        bad += [f"{rel}:{n}: {t}" for n, t in scan(f.read_text(), wip or rel.name == "Challenge.lean")]
        if not wip and re.search(r"import\s+.*\bWIP\b", strip(f.read_text())):
            bad.append(f"{rel}: imports a WIP module")
    if bad:
        sys.exit("FAIL forbidden tokens:\n  " + "\n  ".join(bad))
    print("OK forbidden-token scan")
