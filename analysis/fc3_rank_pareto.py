"""FC-A3 item 3 (descriptive, no new DECISION rung): coverage vs mechanism size for the rule-defined M'2 at rank 4, 8, 16.
Reads results/explain/fc3-dl-s{0,1}-r{4,8,16}.json -> results/explain/fc3-rank-pareto.json, fc3-rank-pareto.png"""
import json
from pathlib import Path
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
XR = Path(__file__).resolve().parent.parent / "results" / "explain"
rows = []
for s in (0, 1):
    for r in (4, 8, 16):
        D = json.load(open(XR / f"fc3-dl-s{s}-r{r}.json"))
        for Ist in (30, 56):
            st = D["stats"][f"M2_I{Ist}"]
            rows.append(dict(seed=s, rank=r, I_star=Ist, mechanism_bits=D["DL_mech"]["M2rule"]["bits"], weights_bits=D["DL_weights"]["bits"],
                             projection_bits=D["DL_mech"]["M2rule_projection_only"]["bits"], coverage_05=st["coverage_05"],
                             coverage_075=st["coverage_075"], median_E=st["median_E"], mean_E_cap2=st["mean_E_cap2"], ndocs=D["ndocs"]))
json.dump(dict(rows=rows, note="descriptive; rank 16 is the DECISION rung; ranks 4 and 8 are not rungs"), open(XR / "fc3-rank-pareto.json", "w"), indent=1)
fig, ax = plt.subplots(figsize=(6.4, 4.0), dpi=150)
col = {30: "#257de0", 56: "#f47230"}
for Ist in (30, 56):
    for s, mk in ((0, "o"), (1, "s")):
        pts = sorted([(rw["mechanism_bits"], rw["coverage_05"], rw["rank"]) for rw in rows if rw["seed"] == s and rw["I_star"] == Ist])
        ax.plot([p[0] for p in pts], [p[1] for p in pts], color=col[Ist], lw=2, marker=mk, ms=7, mec="white", mew=1.5,
                label=f"I* = {Ist}" if s == 0 else None)
        if s == 0:
            for x, y, r in pts:
                ax.annotate(f"r = {r}", (x, y), xytext=(4, -12 if Ist == 56 else 6), textcoords="offset points", fontsize=7, color="#191919")
wb = rows[0]["weights_bits"]
ax.axvline(wb, color="#999999", lw=1, ls=":"); ax.text(wb * 1.0005, 0.62, "DL(weights)", fontsize=7, color="#666666", rotation=90)
ax.axhline(0.85, color="#666666", lw=1, ls="--"); ax.text(wb * 1.0005, 0.855, "0.85", fontsize=7, color="#666666")
ax.set_xlabel("mechanism description length DL(M′₂), bits (weights + stored 64×r projection)", fontsize=8)
ax.set_ylabel("coverage P[E ≤ 0.5], stream 8", fontsize=8); ax.tick_params(labelsize=7)
[ax.spines[k].set_visible(False) for k in ("top", "right")]; ax.grid(axis="y", color="#eeeeee", lw=0.6)
ax.legend(fontsize=7, frameon=False); ax.set_title("FC-A3 rank Pareto (descriptive): circles seed 0, squares seed 1", fontsize=8)
fig.tight_layout(); fig.savefig(XR / "fc3-rank-pareto.png")
for rw in rows: print(rw["seed"], rw["rank"], rw["I_star"], rw["mechanism_bits"], round(rw["coverage_05"], 4), round(rw["coverage_075"], 4))
