"""A10 L2-B: split the kernel modules lean/FiveAxioms/L2B/K/* into cost-balanced shards for CI (greedy LPT).
Costs (CPU-seconds) from the measured local runs (L2B_DESIGN addendum I): R{i}_{a} ~ 11 (i + 1), At ~ 110, As ~ 330, V ~ 200,
Cols ~ 250, RS ~ 40, QM ~ 100; the A8 seed-0 kernel modules (imported by L2B.Main) ~ 650 each.
usage: x_l2b_shards.py NSHARDS SHARD [K56]  -> prints that shard's full module names, one per line.
With K56 (CX3): also the N = 56 extra modules lean/FiveAxioms/L2B/K56/* (analysis/x_l2b_kmods56.py; RS there ~ 760)."""
import heapq, re, sys
from pathlib import Path

n, k = int(sys.argv[1]), int(sys.argv[2])
with56 = sys.argv[3:] == ["K56"]
K = Path(__file__).resolve().parents[1] / "lean/FiveAxioms/L2B/K"
def cost(m):
    if m.startswith("FiveAxioms.A8."):
        return 650
    if m == "FiveAxioms.L2B.K56.RS":
        return 760
    m = m.removeprefix("FiveAxioms.L2B.K56.").removeprefix("FiveAxioms.L2B.K.")
    r = re.fullmatch(r"R(\d+)_\d", m)
    if r:
        return 11 * (int(r[1]) + 1)
    return {"At": 110, "As": 330, "V": 200, "Co": 250, "RS": 40, "QM": 100}[re.match(r"At|As|V|Co|RS|QM", m)[0]]
A8 = [f"FiveAxioms.A8.{m}" for m in ["Cols"] + [f"{x}{t}" for x in "VQ" for t in range(8)]]
K56 = [f"FiveAxioms.L2B.K56.{p.stem}" for p in (K.parent / "K56").glob("*.lean")] if with56 else []
mods = sorted([f"FiveAxioms.L2B.K.{p.stem}" for p in K.glob("*.lean")] + A8 + K56, key=lambda m: (-cost(m), m))
heap = [(0, s) for s in range(n)]; out = {s: [] for s in range(n)}
for m in mods:
    c, s = heapq.heappop(heap); out[s].append(m); heapq.heappush(heap, (c + cost(m), s))
print("\n".join(out[k]))
