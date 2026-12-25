#!/usr/bin/env python3
"""X-REG: the exact target contents of the protected files (docs/XREG_REVIEW.md). Read by tools/apply_xreg.sh and tools/gen_xreg_review.py.
usage: xreg_targets.py comparator|lakefile|protected|names|closure [--generic-only]
`FrozenX.a0_l2b_30` is registered only when lean/SolutionX.lean imports FiveAxioms.L2B.Check (added once the L2-B kernel run is complete)."""
import json, re, sys
from pathlib import Path

R = Path(__file__).resolve().parents[1]; L = R / "lean"
GENERIC_ONLY = "--generic-only" in sys.argv


def names():
    out = []
    for f in ["WIP/Explain.lean"] + ([] if GENERIC_ONLY else ["WIP/A8.lean", "WIP/L2B.lean"]):
        out += [f"FrozenX.{n}" for n in re.findall(r"^theorem (\S+)", (L / f).read_text(), re.M)]
    out.remove("FrozenX.a0_l2b") if "FrozenX.a0_l2b" in out else None  # N = 56: BLOCKED(cost), AMENDED-PENDING
    if "FrozenX.a0_l2b_30" in out and not re.search(r"^import FiveAxioms\.L2B\.Check$", (L / "SolutionX.lean").read_text(), re.M):
        out.remove("FrozenX.a0_l2b_30")
    return out


def comparator():
    c = json.loads((L / "comparator.json").read_text())
    c["challenge_module"], c["solution_module"] = "WIP.ChallengeX", "SolutionX"
    c["theorem_names"] = [n for n in c["theorem_names"] if not n.startswith("FrozenX.")] + names()
    return json.dumps(c, indent=2, ensure_ascii=False) + "\n"


LAKE_ADD = '''
# X-REG (docs/XREG_REVIEW.md): Comparator modules that add the FrozenX statements. Not default targets.
[[lean_lib]]
name = "ChallengeX"
roots = ["WIP.ChallengeX"]
globs = ["WIP.ChallengeX", "WIP.Explain", "WIP.A8", "WIP.L2B"]

[[lean_lib]]
name = "SolutionX"
'''


def lakefile():
    s = (L / "lakefile.toml").read_text()
    return s if 'name = "ChallengeX"' in s else s.rstrip("\n") + "\n" + LAKE_ADD


# the challenge closure: everything WIP.ChallengeX imports from this project is trusted by Comparator, so it is protected
PROT_ADD = """# X-REG (docs/XREG_REVIEW.md): the FrozenX challenge closure (statements + the definitions and generated data they mention)
lean/WIP/ChallengeX.lean
lean/WIP/Explain.lean
lean/WIP/A8.lean
lean/WIP/L2B.lean
lean/FiveAxioms/Softmax.lean
lean/FiveAxioms/ExplainDefs.lean
lean/FiveAxioms/L2BDefs.lean
lean/FiveAxioms/L2BCheck.lean
lean/FiveAxioms/A8/Data.lean
lean/FiveAxioms/A8/S[1-4]/Data.lean
lean/FiveAxioms/L2B/Data.lean
lean/FiveAxioms/L2B/Dhat.lean
lean/FiveAxioms/L2B/S.lean
lean/FiveAxioms/L2B/V.lean
lean/FiveAxioms/L2B/W.lean
lean/FiveAxioms/L2B/A[0-9]*.lean
lean/FiveAxioms/L2B/S[0-9]*.lean
lean/FiveAxioms/L2B/Q[0-9]*.lean
"""


def protected():
    s = (R / "tools/gates/protected.txt").read_text()
    return s if "lean/WIP/ChallengeX.lean" in s else s.rstrip("\n") + "\n" + PROT_ADD


def closure():
    seen, st = set(), ["WIP.ChallengeX"]
    while st:
        m = st.pop(); p = L / (m.replace(".", "/") + ".lean")
        if m in seen or not p.exists():
            continue
        seen.add(m); st += re.findall(r"^import (\S+)", p.read_text(), re.M)
    return sorted(f"lean/{m.replace('.', '/')}.lean" for m in seen)


if __name__ == "__main__":
    what = sys.argv[1]
    if what == "closure":
        print("\n".join(closure()))
    elif what == "names":
        print("\n".join(names()))
    else:
        sys.stdout.write({"comparator": comparator, "lakefile": lakefile, "protected": protected}[what]())
