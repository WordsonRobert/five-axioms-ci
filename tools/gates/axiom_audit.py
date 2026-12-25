#!/usr/bin/env python3
"""G6: #print axioms for every frozen name AND every theorem in the FiveAxioms library."""
import json, re, subprocess, sys
from pathlib import Path

LEAN = Path(__file__).resolve().parents[2] / "lean"
OK = {"propext", "Classical.choice", "Quot.sound"}
sys.path.insert(0, str(Path(__file__).parent))
from forbidden import strip  # noqa: E402


def names():
    out = list(json.loads((LEAN / "comparator.json").read_text())["theorem_names"])
    for f in sorted((LEAN / "FiveAxioms").glob("*.lean")):
        s = strip(f.read_text()); ns = re.search(r"^namespace (\S+)", s, re.M)[1]
        out += [f"{ns}.{m}" for m in re.findall(r"^theorem (\S+)", s, re.M)]
    return out


ns = names()
src = "import Solution\nimport FiveAxioms\n" + "".join(f"#print axioms {n}\n" for n in ns)
(LEAN / "AxiomAudit.lean").write_text(src)
r = subprocess.run(["lake", "env", "lean", "AxiomAudit.lean"], cwd=LEAN, capture_output=True, text=True)
out = re.sub(r"\s+", " ", r.stdout)
found = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out))
clean = set(re.findall(r"'([^']+)' does not depend on any axioms", out))
bad = [n for n in ns if n not in clean and not (n in found and set(found[n].split(", ")) <= OK)]
if r.returncode or bad:
    sys.exit(f"FAIL G6: {bad[:10]}\n{r.stdout[-800:]}{r.stderr[-800:]}")
print(f"OK G6: {len(ns)} theorems use only {sorted(OK)}")
