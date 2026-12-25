"""FC1 (explain/FC_PREREG.md §4-5): ceiling diagnostics on the DIAGNOSTICS stream (8) for the pre-declared rungs M, M'1, M'2, M'3.
- ceiling(r) = P[err_r <= 0.5] on clean pairs (1 <= i <= I*, i not late), for I* in {30, 56};
- the adversarial sup of err_r (hill climb restricted to clean positions <= I*, seeded with the A10 adversarial set);
- heterogeneity trees (depth 4) of err_M on candidate features, with the variance explained by each feature.
usage: fc1_ceiling.py SEED [NDOCS=10000]   -> results/explain/fc1-ceiling-s{SEED}.json"""
import json, sys, time
import numpy as np
from sklearn.tree import DecisionTreeRegressor
from x_l2_common import *

seed = int(sys.argv[1]); ND = int(sys.argv[2]) if len(sys.argv) > 2 else 10_000; STREAM = 8
C = load(seed); T, K, w, R = C.T, C.K, C.w, C.R; t0 = time.time()
RANK = 16
# M'2 structural query term: E_str = Q2(a,b,i) - (q_tok[b] + q_pos[i]), truncated to its top RANK singular directions (read off, not fitted)
Estr = R.Q2[:, :, :T] - (R.q_tok[None, :, None] + R.q_pos[None, None, :T]); sh = Estr.shape
Uu, Ss, Vv = np.linalg.svd(Estr.reshape(-1, sh[-1]), full_matrices=False)
Er = ((Uu[:, :RANK] * Ss[:RANK]) @ Vv[:RANK]).reshape(sh)
sv = (Ss / Ss[0]).round(4).tolist()


def rungs(x):
    """Logits of the network and of each rung on contexts x [n, T]."""
    f = fwd(C, x); out = dict(net=f["logits"], M=mparts(C, x)["logits"])
    u2, _ = lnz(f["h1"], *w.ln[1]); K2n = u2 @ w.Wk[1]; V2 = u2 @ (w.Wv[1] @ w.Wo[1])
    pv, cur, jj = np.concatenate([x[:, :1], x[:, :-1]], 1), x, np.broadcast_to(np.arange(T), x.shape)
    qb = R.q_tok[cur] + R.q_pos[:T][None]
    for name, q in (("M1", qb), ("M2", qb + Er[pv, cur, jj]), ("M3", R.Q2[pv, cur, jj])):
        a = softmax_causal(np.einsum("nid,njd->nij", q, K2n)); out[name] = readout(C, f["h1"], V2, a)
    out["sf"] = f["sf"]; out["s2"] = f["s2"]
    return out


NAMES = ["M", "M1", "M2", "M3"]


def errs(x):
    o = rungs(x); return {r: eps(o["net"], o[r]) for r in NAMES} | dict(sf=o["sf"], s2=o["s2"])


late = np.array(json.load(open(XR / f"e5-a0-s{seed}.json"))["late_positions"])
def clean_mask(Istar):
    m = np.zeros(T, bool); m[1:Istar + 1] = True; m[late[late < T]] = False; return m


X = universe.corpus(C.u, ND, stream=STREAM)[0][:, :T]
E = batched(errs, X, 250)
# features for the heterogeneity trees (A10 / FC_PREREG psi components)
mt = matched(X); pv = np.concatenate([X[:, :1], X[:, :-1]], 1); jj = np.arange(T)
lamk = C.lam[pv, X, jj]; lamk[:, 0] = 0
feat = dict(N=mt.sum(-1), max_lam_matched=np.where(mt, lamk[:, None, :], 0).max(-1), sum_lam_matched=np.where(mt, lamk[:, None, :], 0).sum(-1),
            query_lam=lamk, pos=np.broadcast_to(jj, X.shape), sigma_LN2=E["s2"], sigma_LNf=E["sf"],
            n_distinct_prev=np.array([[len(set(r[:i + 1])) for i in range(T)] for r in pv]))
out = dict(seed=seed, stream=STREAM, ndocs=ND, rank_M2=RANK, svals_rel=sv[:20], rungs={})
for Istar in (30, 56):
    m = np.broadcast_to(clean_mask(Istar)[None], X.shape)
    blk = {}
    for r in NAMES:
        e = E[r][m]
        blk[r] = dict(n=int(e.size), ceiling=float((e <= 0.5).mean()), ceiling_075=float((e <= 0.75).mean()),
                      q=[float(v) for v in np.quantile(e, [0.5, 0.9, 0.99, 0.999, 1.0])], mean=float(e.mean()))
    out["rungs"][str(Istar)] = blk
# heterogeneity tree for M (I* = 56 range), single features and all together
m = np.broadcast_to(clean_mask(56)[None], X.shape); y = E["M"][m]; F = np.stack([np.asarray(v)[m] for v in feat.values()], 1).astype(float)
rng = np.random.default_rng(0); sub = rng.choice(len(y), min(200_000, len(y)), replace=False)
tr = DecisionTreeRegressor(max_depth=4, min_samples_leaf=200, random_state=0).fit(F[sub], y[sub])
out["tree_M"] = dict(r2_all=float(tr.score(F[sub], y[sub])),
                     importance={k: float(v) for k, v in zip(feat, tr.feature_importances_)},
                     r2_single={k: float(DecisionTreeRegressor(max_depth=4, min_samples_leaf=200, random_state=0).fit(F[sub][:, [n]], y[sub])
                                         .score(F[sub][:, [n]], y[sub])) for n, k in enumerate(feat)})
# adversarial sup per rung (positions 1..I*, I* = 30 and 56), hill climb seeded by the A10 adversarial contexts
adv0 = np.array(json.load(open(XR / f"l2-adv-s{seed}.json"))["contexts"])[:, :T]
out["adversarial"] = {}
for Istar in (30, 56):
    cm = clean_mask(Istar); out["adversarial"][str(Istar)] = {}
    for r in NAMES:
        def obj(x):
            e = batched(lambda xb: (lambda o: eps(o["net"], o[r]))(rungs(xb)), x, 250); return np.where(cm[None], e, -1).max(-1)
        g = np.random.default_rng(13); Rn, B, rounds = 40, 25, 15
        cur = np.concatenate([adv0[:Rn // 2], g.integers(0, K, (Rn - Rn // 2, T))]); val = obj(cur)
        for _ in range(rounds):
            prop = np.repeat(cur, B, 0); idx = g.integers(0, T, len(prop)); prop[np.arange(len(prop)), idx] = g.integers(0, K, len(prop))
            pvv = obj(prop).reshape(Rn, B); j = pvv.argmax(1); best = pvv[np.arange(Rn), j]; imp = best >= val
            cur[imp] = prop.reshape(Rn, B, T)[np.arange(Rn), j][imp]; val = np.where(imp, best, val)
        out["adversarial"][str(Istar)][r] = dict(max=float(val.max()), median_of_climbs=float(np.median(val)))
out["seconds"] = time.time() - t0
json.dump(out, open(XR / f"fc1-ceiling-s{seed}.json", "w"), indent=1)
print(json.dumps({k: out[k] for k in ("rungs", "adversarial", "tree_M")}, indent=1))
