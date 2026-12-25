#!/usr/bin/env python3
"""G9: every \\lean{name} in the blueprint is a declaration Lean can resolve."""
import re, subprocess, sys
from pathlib import Path
R = Path(__file__).resolve().parents[2]
ns = [n.strip() for g in re.findall(r"\\lean\{([^}]*)\}", (R / "blueprint/src/content.tex").read_text()) for n in g.split(",")]
f = R / "lean/.lake/BlueprintCheck.lean"; f.write_text("import FiveAxioms\nimport Solution\n" + "".join(f"#check @{n}\n" for n in ns))
r = subprocess.run(["lake", "env", "lean", str(f)], cwd=R / "lean", capture_output=True, text=True)
sys.exit("FAIL G9\n" + r.stdout[-1500:]) if r.returncode or not ns else print(f"OK G9 ({len(ns)} declarations)")
