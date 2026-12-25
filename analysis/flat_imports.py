"""Rewrite the import header of an aggregator module to import its whole project closure directly.
Lake 4.37 copies the full log of every transitively-but-not-directly imported module into a module's trace
(module-system warnings from Defs.lean, a protected non-module file importing Mathlib), which grows exponentially with
import depth; importing the closure directly keeps aggregator traces small. Semantics are unchanged (same environment).
usage: python flat_imports.py lean/FiveAxioms/FC/T0/RTab.lean [...]"""
import re, sys
from pathlib import Path
LEAN = Path(__file__).resolve().parents[1] / "lean"
PROJ = ("FiveAxioms", "WIP", "Challenge", "Solution")
def imports(mod):
    f = LEAN / (mod.replace(".", "/") + ".lean")
    return [l.split()[1] for l in f.read_text().splitlines() if l.startswith("import ")]
def closure(mods):
    seen, st = [], list(mods)
    while st:
        m = st.pop()
        if m in seen or not m.startswith(PROJ): continue
        seen.append(m); st += imports(m)
    return seen
def flatten_text(text):
    src = text.splitlines()
    own = [l.split()[1] for l in src if l.startswith("import ")]
    proj = sorted(set(closure([m for m in own if m.startswith(PROJ)])))
    ext = [m for m in own if not m.startswith(PROJ)]
    body = [l for l in src if not l.startswith("import ")]
    return "\n".join([f"import {m}" for m in ext + proj] + body) + "\n"
if __name__ == "__main__":
    for p in sys.argv[1:]:
        f = Path(p).resolve(); t = f.read_text(); n = flatten_text(t)
        f.write_text(n); print(f.name, t.count("\nimport ") + t.startswith("import "), "->", n.count("import "), "imports")
