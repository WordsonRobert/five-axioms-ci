"""A10 L2-B: summarise the kernel build of lean/FiveAxioms/L2B/K/* into results/explain/l2b-kernel.json.
Input: the build log written by the module runner (lines "<module> EXIT <code> <secs>s peak <KB>KB"); a module counts only with EXIT 0.
Also records the theorem count of the generated modules and the pair count of the N-row statement.
usage: x_l2b_kernel_summary.py LOG N [K56]   (K56, CX3: also the N = 56 modules L2B/K56/*, keyed "K56.<m>";
-> results/explain/l2b-kernel-56.json)"""
import json, re, sys
from pathlib import Path

R = Path(__file__).resolve().parents[1]
log, N = Path(sys.argv[1]), int(sys.argv[2])
with56 = sys.argv[3:] == ["K56"]
mods = {}
for ln in log.read_text().splitlines():
    m = re.fullmatch(r"(\S+) EXIT (\d+) (\d+)s peak (\d+)KB", ln.strip())
    if m:
        if m[1].startswith("FiveAxioms.A8."):
            continue
        mods.setdefault(m[1].removeprefix("FiveAxioms.L2B.").removeprefix("K.") if with56 else m[1].removeprefix("FiveAxioms.L2B.K."), []).append(dict(exit=int(m[2]), seconds=int(m[3]), peak_kb=int(m[4])))
K = R / "lean/FiveAxioms/L2B/K"
gen = sorted(p.stem for p in K.glob("*.lean")) + (sorted(f"K56.{p.stem}" for p in (K.parent / "K56").glob("*.lean")) if with56 else [])
src = lambda m: (K.parent / "K56" / f"{m[4:]}.lean") if m.startswith("K56.") else (K / f"{m}.lean")
ok = {m: [r for r in v if r["exit"] == 0][-1] for m, v in mods.items() if any(r["exit"] == 0 for r in v)}
missing = [m for m in gen if m not in ok]
out = dict(N=N, modules=len(gen), modules_ok=len(ok), missing=missing,
           kernel_theorems=sum(src(m).read_text().count("decide +kernel") for m in gen),
           pairs=64 * (32 * N * (N + 1) + 8 * N),
           cpu_hours=sum(r["seconds"] for r in ok.values()) / 3600, wall_note="seconds per module are wall time of one lean process (single-threaded kernel)",
           max_peak_gb=max(r["peak_kb"] for r in ok.values()) / 2 ** 20 if ok else None,
           failed_attempts=sum(1 for v in mods.values() for r in v if r["exit"] != 0),
           per_module={m: ok[m] for m in sorted(ok)})
(R / ("results/explain/l2b-kernel-56.json" if with56 else "results/explain/l2b-kernel.json")).write_text(json.dumps(out, indent=1))
print({k: v for k, v in out.items() if k != "per_module"})
