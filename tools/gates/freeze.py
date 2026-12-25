#!/usr/bin/env python3
"""Hash manifest of protected files, kept outside the repo ($FIVEAX_TRUST, default /etc/fiveax).
freeze.py freeze  = human/root only;  freeze.py verify = gate G1. New files in protected dirs also fail."""
import hashlib, os, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
MAN = Path(os.environ.get("FIVEAX_TRUST", "/etc/fiveax")) / "FROZEN.sha256"


def current():
    out = set()
    for g in (ROOT / "tools/gates/protected.txt").read_text().splitlines():
        g = g.strip()
        if g and not g.startswith("#"):
            out |= {p for p in ROOT.glob(g + "/*" if g.endswith("**") else g) if p.is_file() and "__pycache__" not in p.parts}
    return {p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(out)}


new = current()
if sys.argv[1:] == ["freeze"]:
    MAN.parent.mkdir(parents=True, exist_ok=True)
    MAN.write_text("".join(f"{h}  {f}\n" for f, h in new.items())); print(f"froze {len(new)} files -> {MAN}")
elif not MAN.exists():
    sys.exit(f"FAIL G1: {MAN} missing; a human runs `make freeze` after reviewing Challenge.lean")
else:
    old = {l[66:]: l[:64] for l in MAN.read_text().splitlines()}
    bad = sorted(f for f in old.keys() | new.keys() if old.get(f) != new.get(f))
    sys.exit("FAIL G1 frozen files differ: " + ", ".join(bad)) if bad else print(f"OK G1 ({len(new)} files)")
