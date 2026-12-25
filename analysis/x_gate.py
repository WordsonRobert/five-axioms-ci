"""E1 gate (explain/EXPLAIN_PREREG.md §3): w(N) < Bayes weight in bins N in {5-7, >=8} for all 5 seeds. usage: x_gate.py PREFIX -> results/explain/gate-PREFIX.json"""
import json, sys
from pathlib import Path
import numpy as np
from x_common import load, runs
from fiveax.data import bayes, universe
from fiveax.explain import mech

ROOT = Path(__file__).resolve().parents[1]
pre = sys.argv[1] if len(sys.argv) > 1 else "ms"; rows = []
for d in runs(pre):
    m, u, c, met = load(d); E = universe.corpus(u, 1024, stream=5)[0]; Q = universe.global_table(u)
    p = mech.softmax(mech.net_logits(m, E)); pb = bayes.pstar(E, Q, u.alpha)
    cw = mech.count_weight(p, E, Q, u.alpha, [(1, 1), (2, 2), (3, 4), (5, 7), (8, 10_000)])
    from fiveax import stats
    S = float(stats.hellinger2(p, pb).mean())
    rows.append(dict(run=d.rsplit("/", 1)[1], seed=c["train"]["seed"], final_step=met["final_step"], converged=met["final_step"] < c["train"]["steps"], H2_net_bayes=S, w=cw,
                     gate=all(b["w"] < b["w_bayes"] for b in cw if b["lo"] >= 5)))
    print(rows[-1]["run"], rows[-1]["final_step"], "H2", round(S, 5), [(b["lo"], round(b["w"], 3), round(b["w_bayes"], 3), b["n"]) for b in cw], "gate", rows[-1]["gate"])
out = dict(prefix=pre, n=len(rows), gate_all=len(rows) == 5 and all(r["gate"] for r in rows), rows=rows)
(ROOT / "results/explain").mkdir(parents=True, exist_ok=True); json.dump(out, open(ROOT / f"results/explain/gate-{pre}.json", "w"), indent=1)
print("GATE", out["gate_all"])
