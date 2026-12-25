"""Mechanism diagnostics + empirical eps on random contexts (E5 part i, quick: 4 096 stream-6 contexts). usage: x_mech.py PREFIX"""
import json, sys
from pathlib import Path
import numpy as np, torch
from x_common import load, runs
from fiveax.data import bayes, universe
from fiveax.explain import mech

ROOT = Path(__file__).resolve().parents[1]; pre = sys.argv[1]; out = []
for d in runs(pre):
    m, u, c, met = load(d); X = universe.corpus(u, 4096, stream=6)[0]; T = X.shape[1]; Q = universe.global_table(u)
    mon = universe.corpus(u, 256, stream=4)[0]; nl = lambda p: float(-np.log(np.take_along_axis(p[:, :-1], mon[:, 1:, None], -1)).mean())
    nll = nl(mech.softmax(mech.net_logits(m, mon))); nb = nl(bayes.pstar(mon, Q, u.alpha)); nq = nl(Q[mon])
    with torch.no_grad():
        _, A = m.double()(torch.tensor(X[:512]), return_attn=True)
    a1, a2 = A[0].numpy(), A[1].numpy(); x = X[:512]
    I, J = np.meshgrid(np.arange(T), np.arange(T), indexing="ij")
    prv = np.broadcast_to((J == I - 1) | ((I == 0) & (J == 0)), a1.shape)
    pv = np.concatenate([x[:, :1], x[:, :-1]], 1); mt = (pv[:, None, :] == x[:, :, None]); mt[:, :, 0] = False; mt &= np.tril(np.ones((T, T), bool))
    R = mech.readoff(m); net = mech.net_logits(m, X); M = mech.mech_logits(R, X); Mm = mech.mech_logits(R, X, minimal=True)
    e, em = mech.eps(net, M), mech.eps(net, Mm); scale = float(np.abs(net - net.mean(-1, keepdims=True)).mean())
    r = dict(run=d.rsplit("/", 1)[1], nll=nll, nll_bayes=nb, nll_bigram=nq, icl_gain_frac=(nq - nll) / (nq - nb),
             L1_prev_mass=float((a1 * prv).sum(-1).mean()), L2_match_mass=float((a2 * mt).sum(-1)[:, 1:].mean()),
             L2_match_chance=float((mt.sum(-1)[:, 1:] / (np.arange(1, T) + 1)).mean()),
             beta=R.beta, sigma=R.sigma, eps_mean=float(e.mean()), eps_p99=float(np.quantile(e, .99)), eps_max=float(e.max()),
             eps_min_mean=float(em.mean()), logit_scale=scale)
    out.append(r); print(json.dumps({k: (round(v, 4) if isinstance(v, float) else v) for k, v in r.items()}))
(ROOT / "results/explain").mkdir(parents=True, exist_ok=True); json.dump(out, open(ROOT / f"results/explain/mech-{pre}.json", "w"), indent=1)
