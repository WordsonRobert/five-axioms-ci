"""A7 acceptance (Branch A gates of A3, evaluated on the trained input length T-1). Derived from the A2 (explain/AMENDMENTS.md A2): per candidate, all 5 seeds must pass (a) underweighting gate in the two largest-N bins, (b) layer-1
mass on i-1 >= 0.90, (c) in-context gain >= 0.90. Looks only at the network (never at M or eps). usage: x_accept.py c1 c2 c3 c4"""
import json, sys
from pathlib import Path
import numpy as np, torch
from x_common import load, runs
from fiveax.data import bayes, universe
from fiveax.explain import mech

ROOT = Path(__file__).resolve().parents[1]; res = {}
for pre in sys.argv[1:]:
    rows = []
    for d in runs(pre):
        m, u, c, met = load(d); T = u.T; Q = universe.global_table(u)
        bins = [(5, 7), (8, 10_000)] if T == 32 else [(5, 9), (10, 10_000)]
        E = universe.corpus(u, 1024, stream=5)[0][:, :T - 1]; cw = mech.count_weight(mech.softmax(mech.net_logits(m, E)), E, Q, u.alpha, bins)
        X = universe.corpus(u, 512, stream=6)[0][:, :T - 1]
        with torch.no_grad():
            _, A = m.double()(torch.tensor(X), return_attn=True)
        a1 = A[0].numpy(); prevm = float(np.mean([a1[:, i, i - 1].mean() for i in range(1, T - 1)]))
        mon = universe.corpus(u, 256, stream=4)[0][:, :T - 1]; nl = lambda p: float(-np.log(np.take_along_axis(p[:, :-1], mon[:, 1:, None], -1)).mean())
        nll, nb, nq = nl(mech.softmax(mech.net_logits(m, mon))), nl(bayes.pstar(mon, Q, u.alpha)), nl(Q[mon])
        gain = (nq - nll) / (nq - nb)
        ok = dict(a=all(b["w"] < b["w_bayes"] for b in cw), b=prevm >= 0.90, c=gain >= 0.90)
        rows.append(dict(run=d.rsplit("/", 1)[1], w=cw, L1_prev=prevm, gain=gain, nll=nll, pass_=all(ok.values()), **{f"ok_{k}": v for k, v in ok.items()}))
        print(pre, rows[-1]["run"][:12], "prev %.3f gain %.3f" % (prevm, gain), [(b["lo"], round(b["w"], 3), round(b["w_bayes"], 3)) for b in cw], ok)
    res[pre] = dict(n=len(rows), accept=len(rows) == 5 and all(r["pass_"] for r in rows), rows=rows)
    print(pre, "ACCEPT" if res[pre]["accept"] else "reject", f"({len(rows)} runs)")
first = next((p for p in sys.argv[1:] if res[p]["accept"]), None); print("TARGET:", first)
json.dump(dict(order=sys.argv[1:], target=first, candidates=res), open(ROOT / "results/explain/accept-A7.json", "w"), indent=1)
