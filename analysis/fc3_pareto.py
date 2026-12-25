"""FC3: ladder Pareto (DL, coverage, mean E) from results/explain/fc3-dl-s*.json and the FC2 rung results.
-> results/explain/fc3-pareto.json, results/explain/fc3-pareto.png"""
import json
from pathlib import Path
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
XR = Path(__file__).resolve().parent.parent / "results" / "explain"
J = lambda f: json.load(open(XR / f))
dl = {s: J(f"fc3-dl-s{s}.json") for s in (0, 1)}
rows = []
for s in (0, 1):
    d = dl[s]; E = d["DL_E"]
    for rung, key in (("M2", "M2"), ("M3", "M3")):
        for Ist in (30, 56):
            st = d["stats"][f"{rung}_I{Ist}"]
            rows.append(dict(seed=s, rung=rung, I_star=Ist, DL_mech_bits=d["DL_mech"][key]["bits"], DL_E_bits=E["total_bits"] if rung == "M2" else
                             E["total_bits"] - E["per_table"]["nEt2"]["bits"], coverage_05=st["coverage_05"], coverage_075=st["coverage_075"],
                             median_E=st["median_E"], mean_E_cap2=st["mean_E_cap2"], frac_inf=st["frac_inf"], ndocs=d["ndocs"]))
r0, r1 = J("fc2-r0-s0.json"), J("fc2-R1-s0-dev.json")
for name, d in (("M-R0", r0), ("M-R1", r1)):
    rows.append(dict(seed=0, rung=name, I_star=56, DL_mech_bits=dl[0]["DL_mech"]["M"]["bits"], DL_E_bits=None, coverage_05=d["coverage_05"],
                     coverage_075=d["coverage_075"], ndocs=d["ndocs"], note="DL(E) not counted (rung missed; oracle cap 0.658 < 0.85)"))
ref = dict(DL_weights_bits={s: dl[s]["DL_weights"]["bits"] for s in (0, 1)}, DL_forward_src_bits=dl[0]["DL_forward_src_bits"],
           oracle_cap={s: {k: v["coverage_05"] for k, v in J(f"fc2-oracle-s{s}.json")["rungs"].items()} for s in (0,)},
           frozen_rung="M2 (first rung of the pre-declared ladder that reaches 0.85 on diagnostics; M'1 skipped, oracle cap 0.672)")
json.dump(dict(rows=rows, ref=ref), open(XR / "fc3-pareto.json", "w"), indent=1)
col = {"M-R0": "#257de0", "M-R1": "#257de0", "M2": "#f47230", "M3": "#00b894"}
lab = {"M-R0": "M, R0", "M-R1": "M, R1", "M2": "M′₂ (frozen)", "M3": "M′₃"}
fig, ax = plt.subplots(figsize=(6.4, 4.0), dpi=150)
for rw in rows:
    if rw["I_star"] != 56:
        continue
    tot = rw["DL_mech_bits"] + (rw["DL_E_bits"] or 0)
    ax.scatter(tot, rw["coverage_05"], s=56, color=col[rw["rung"]], marker="o" if rw["seed"] == 0 else "s", edgecolor="white", linewidth=1.5, zorder=3)
for k, (x, y, dx, dy) in {"M-R0": (9e7, 0.009, 1.0, 0.04), "M-R1": (9e7, 0.018, 1.0, 0.10), "M2": (2.8e7, 0.894, 1.0, -0.09),
                          "M3": (4.8e7, 0.906, 1.0, 0.04)}.items():
    ax.annotate(lab[k], (x, y), xytext=(x * dx, y + dy), fontsize=8, color="#191919")
ax.axhline(0.85, color="#666666", lw=1, ls="--"); ax.text(1.2e6, 0.86, "ceiling target 0.85", fontsize=7, color="#666666")
ax.axvline(dl[0]["DL_weights"]["bits"], color="#999999", lw=1, ls=":"); ax.text(dl[0]["DL_weights"]["bits"] * 1.08, 0.45, "DL(weights)", fontsize=7, color="#666666", rotation=90)
ax.set_xscale("log"); ax.set_xlim(1e6, 2e8); ax.set_ylim(-0.02, 1.02)
ax.set_xlabel("description length DL(M′) + DL(E), bits (log)", fontsize=8); ax.set_ylabel("coverage P[E ≤ 0.5], I* = 56, stream 8", fontsize=8)
ax.tick_params(labelsize=7); [ax.spines[s].set_visible(False) for s in ("top", "right")]; ax.grid(axis="y", color="#eeeeee", lw=0.6)
ax.set_title("FC3 ladder: circles seed 0, squares seed 1 (M rungs: seed 0, DL(E) not counted)", fontsize=8)
fig.tight_layout(); fig.savefig(XR / "fc3-pareto.png")
print(json.dumps(rows, indent=0)[:1500])
