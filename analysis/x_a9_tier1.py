"""A9 step 3 (explain/PREREG_A9.md): exact-integer twin of the Tier 1' cell bounds, GO/NO-GO on 1e5 A0 seed-0 contexts.
usage: x_a9_tier1.py [seed] [ndocs]"""
import json, sys, time
from pathlib import Path
import numpy as np, torch, yaml
from fiveax.data import bayes, universe
from fiveax.explain import eps_cell as ec, mech, mech_ln
from fiveax.models.attn_only import Transformer

ROOT = Path(__file__).resolve().parents[1]
seed = int(sys.argv[1]) if len(sys.argv) > 1 else 0; ND = int(sys.argv[2]) if len(sys.argv) > 2 else 100_000
dd = ROOT / f"explain/checkpoints/a0-s{seed}"; c = yaml.safe_load(open(dd / "config.yaml")); u = universe.UniverseConfig(**c["universe"])
m = Transformer(u.vocab, d=64, layers=2, heads=1, max_len=u.T); m.load_state_dict(torch.load(dd / "final.pt")); m.eval(); T = u.T - 1
cert = json.load(open(ROOT / f"results/explain/a8-cert{'' if seed == 0 else f'-s{seed}'}.json"))
lam_f = np.array(cert["lam"]); lam_int = np.rint(lam_f * 2 ** 30).astype(np.int64)        # json keeps 6 decimals -> round UP to stay sound
lam_int = np.ceil(lam_f * 2 ** 30 + 2 ** 30 * 1e-6).astype(np.int64)
late = set(json.load(open(ROOT / f"results/explain/e5-a0-s{seed}.json"))["late_positions"])
t0 = time.time(); w = mech_ln.weights(m); tb = ec.build(w, lam_int, T); print("tables", round(time.time() - t0), "s", flush=True)
per = {(meth, var): None for meth in "NB" for var in ("phi", "phip")}
for var in ("phi", "phip"):
    t0 = time.time(); bq = ec.bounds(tb, var); print("bounds", var, round(time.time() - t0), "s", flush=True)
    for meth in "NB":
        per[(meth, var)] = ec.cell_table(tb, bq[meth], late)
R = mech_ln.readoff(m, T); Q = universe.global_table(u)
X = universe.corpus(u, ND, stream=6)[0][:, :T]
lam_tab = np.minimum(lam_int / 2 ** 30, 1.0)
cov = {k: {"n": 0, "le25": 0, "le50": 0, "le100": 0} for k in per}; viol = {k: 0 for k in per}; gaps = {k: [] for k in per}
sq = {k: 0.0 for k in per}; sq_true = 0.0; hn = 0.0; hm = 0.0; npairs = 0; err_all = []
for s0 in range(0, ND, 5000):
    x = X[s0:s0 + 5000]
    net = mech_ln.net_forward(m, x)[0]; mm = mech_ln.mech_logits(w, R, x)
    err = np.abs(net - mm).max(-1); err_all.append(np.quantile(err, [0.5, 0.9, 0.99, 1.0]))
    pn, pm, pb = mech.softmax(net), mech.softmax(mm), bayes.pstar(x, Q, u.alpha)
    hn += (1 - np.sqrt(pn * pb).sum(-1)).sum(); hm += (1 - np.sqrt(pm * pb).sum(-1)).sum(); npairs += err.size
    sq_true += ((np.expm1(err)) ** 2 / 2).sum()
    N, Lm, Lp = ec.phi(x, lam_tab); rg = ec.regime_idx(N); cl = np.isin(np.arange(T), list(late)).astype(int)[None].repeat(len(x), 0)
    for (meth, var), tab in per.items():
        bk = ec.bucket_idx(Lm if var == "phi" else Lp); eh = tab[rg, cl, bk]
        viol[(meth, var)] += int((eh < err - 1e-12).sum())
        clean = cl == 0; e = eh[clean]
        cov[(meth, var)]["n"] += int(clean.sum())
        for k_, th in (("le25", .25), ("le50", .5), ("le100", 1.0)):
            cov[(meth, var)][k_] += int((e <= th).sum())
        sq[(meth, var)] += float((np.expm1(np.minimum(eh, 700)) ** 2 / 2).sum())
        gaps[(meth, var)].append(np.quantile(eh - err, [0.0, 0.5, 1.0]))
    print(s0, flush=True)
Sn, Sm = hn / npairs, hm / npairs
out = dict(seed=seed, ndocs=ND, S_net=Sn, S_M=Sm, delta_true=float(np.sqrt(sq_true / npairs)), err_quantiles=np.max(err_all, 0).tolist(), pairs={})
for k in per:
    D = float(np.sqrt(sq[k] / npairs)); lo = max(0.0, np.sqrt(Sm) - D) ** 2; hi = (np.sqrt(Sm) + D) ** 2
    cv = {kk: v / cov[k]["n"] for kk, v in cov[k].items() if kk != "n"}
    out["pairs"][f"{k[0]}/{k[1]}"] = dict(coverage=cv, violations=viol[k], delta=D, band=[lo, hi], band_width=hi - lo,
                                         crit1=bool(cv["le50"] >= 0.70), crit2=bool((hi - lo) < Sn), table=per[k].tolist(),
                                         gap_min_med_max=np.array(gaps[k]).mean(0).tolist())
sel = max(per, key=lambda k: (out["pairs"][f"{k[0]}/{k[1]}"]["coverage"]["le50"], k[0] == "N", k[1] == "phi"))
ps = out["pairs"][f"{sel[0]}/{sel[1]}"]
out["selected"] = f"{sel[0]}/{sel[1]}"; out["GO"] = bool(ps["crit1"] and ps["crit2"])
out["delta_true_band_width"] = float((np.sqrt(Sm) + out["delta_true"]) ** 2 - max(0.0, np.sqrt(Sm) - out["delta_true"]) ** 2)
json.dump(out, open(ROOT / f"results/explain/a9-tier1-s{seed}.json", "w"), indent=1)
print(json.dumps({k: v for k, v in out.items() if k != "pairs"}, indent=1))
for k, v in out["pairs"].items():
    print(k, v["coverage"], "viol", v["violations"], "delta", round(v["delta"], 4), "width", v["band_width"], "crit", v["crit1"], v["crit2"])
