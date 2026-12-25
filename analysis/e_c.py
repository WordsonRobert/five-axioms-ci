"""E-C (exploratory): SGD escape times vs init scale on the dev split. Rule and predictions declared in DECISIONS.md (E-C declaration).
usage: e_c.py -> results/calibration/e_c.json"""
import glob, json
from pathlib import Path
import numpy as np, yaml
from fiveax.data import bayes, universe

ROOT = Path(__file__).resolve().parents[1]; RUNS = "/home/user/fa-runs/results"


def levels(u):
    mon = universe.corpus(u, 256, stream=4)[0]; Q = universe.global_table(u)
    nl = lambda p: float(-np.log(np.take_along_axis(p[:, :-1], mon[:, 1:, None], -1)).mean())
    return np.log(u.K), nl(Q[mon]), nl(bayes.pstar(mon, Q, u.alpha))


def cross(hist, thr):
    return next((s for s, v in hist if v <= thr), None)


if __name__ == "__main__":
    rows = []; L = None
    for m in sorted(glob.glob(f"{RUNS}/sgd-sig*/metrics.json")):
        d = m.rsplit("/", 1)[0]; c = yaml.safe_load(open(d + "/config.yaml")); u = universe.UniverseConfig(**c["universe"])
        L = L or levels(u); h = json.load(open(m))["monitor_nll"]
        rows.append(dict(run=d.rsplit("/", 1)[1], sigma=c["train"]["init_scale"], seed=c["train"]["seed"],
                         t1=cross(h, (L[0] + L[1]) / 2), t2=cross(h, (L[1] + L[2]) / 2), final_nll=h[-1][1]))
    ok = [r for r in rows if r["t1"] and r["t2"]]
    out = dict(label="EXPLORATORY (E-C). Gains estimated from the slopes; P2/P3 test internal consistency of A3 only.",
               levels=dict(L0=L[0], L1=L[1], L2=L[2]) if L else None, rows=rows, censored=len(rows) - len(ok))
    if len(ok) >= 3:
        x = np.log([1 / r["sigma"] for r in ok]); t1 = np.array([r["t1"] for r in ok], float); t2 = np.array([r["t2"] for r in ok], float)
        b1, a1 = np.polyfit(x, t1, 1); b2, a2 = np.polyfit(x, t2, 1)
        r1 = 1 - ((t1 - (a1 + b1 * x)) ** 2).sum() / ((t1 - t1.mean()) ** 2).sum(); r2 = 1 - ((t2 - (a2 + b2 * x)) ** 2).sum() / ((t2 - t2.mean()) ** 2).sum()
        g1, g2 = 1 / b1 if b1 > 0 else float("nan"), 1 / b2 if b2 > 0 else float("nan")
        by = {s: [(r["t2"] / r["t1"], (r["t2"] - r["t1"]) / r["t1"]) for r in ok if r["sigma"] == s] for s in sorted({r["sigma"] for r in ok})}
        out |= dict(log_inv_sigma=list(x), t1=list(t1), t2=list(t2), slope_t1=b1, slope_t2=b2, R2_t1=r1, R2_t2=r2, g1=g1, g2=g2,
                    pred_ratio=g1 / g2, pred_gap=g1 / g2 - 1,
                    by_sigma={str(s): dict(ratio=float(np.mean([v[0] for v in vs])), gap=float(np.mean([v[1] for v in vs])), n=len(vs)) for s, vs in by.items()})
        out["paper"] = dict(ecSlopeOne=b1, ecSlopeTwo=b2, ecRtwoOne=r1, ecRtwoTwo=r2, ecPredRatio=g1 / g2, ecCensored=out["censored"])
    print(json.dumps({k: v for k, v in out.items() if k != "rows"}, indent=1, default=float))
    for r in rows:
        print(r)
    json.dump(out, open(ROOT / "results/calibration/e_c.json", "w"), indent=1, default=float)
