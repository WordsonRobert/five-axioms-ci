"""Rewrite a module's project imports to the transitive reduction of its project closure (minimal imports).
Lake 4.37 concatenates the import-info job logs of every direct import into a module's log, so the module-system
warnings of Defs.lean (protected, non-module, imports Mathlib) are re-printed once per weighted import path:
log(M) ~ own(M) + 2 * sum(log(d) for d direct). Minimal imports minimise this; flat imports maximise it.
Semantics are unchanged (same closure, same environment). usage: python min_imports.py FILE.lean [...]"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).parent))
from flat_imports import LEAN, PROJ, imports, closure  # noqa: E402


def min_text(text: str) -> str:
    src = text.splitlines()
    own = [l.split()[1] for l in src if l.startswith("import ")]
    proj = set(closure([m for m in own if m.startswith(PROJ)]))
    covered = set()
    for m in proj:
        covered |= set(closure([x for x in imports(m) if x.startswith(PROJ)]))
    keep = sorted(proj - covered)
    ext = [m for m in own if not m.startswith(PROJ)]
    body = [l for l in src if not l.startswith("import ")]
    return "\n".join([f"import {m}" for m in ext + keep] + body) + "\n"


if __name__ == "__main__":
    for p in sys.argv[1:]:
        f = Path(p).resolve(); t = f.read_text(); n = min_text(t)
        f.write_text(n); print(f.name, n.count("import "), "imports")
