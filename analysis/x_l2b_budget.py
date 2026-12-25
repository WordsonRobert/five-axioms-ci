"""A10 L2-B per-phi error-budget table (PREREG_L2 Outputs; addendum A10.1 strata). Rebuilds the certificate mirror
(fiveax/explain/l2b_cert.py, identical to the kernel-checked Lean checker), evaluates 10^4 stream-8 documents, and reports per cell
phi = (query-lambda bucket, matched-lambda bucket), split by stratum S-clean (every matched key lambda <= 0.2) / S-broken:
share of pairs, certified statement bound (cell Delta-hat) and per-pair interval half-width quantiles, true |score error| quantiles,
and the matched/unmatched split. usage: x_l2b_budget.py SEED NDOCS"""
import json, re, sys, time
import numpy as np
from x_l2_common import *
from fiveax.explain import l2b_cert as lc, mech_ln

seed = int(sys.argv[1]); ND = int(sys.argv[2])
C = load(seed); T, K = C.T, C.K; imax = 56
src = (ROOT / "lean/FiveAxioms/A8/Data.lean").read_text()
def block(name):
    m = re.search(rf"noncomputable def D{seed}_{name} : [^\n]*:=\n(.*?)\n\n", src, re.S); return m.group(1)
ul = {}; vals = [(int(a), int(b)) for a, b in re.findall(r"X\.Iv\.mk \((-?\d+)\) \((-?\d+)\)", block("ul"))]
for n, (t, k) in enumerate([(t, k) for t in range(K) for k in range(T)]):
    ul[t, k] = vals[n * 64:(n + 1) * 64]
lam = np.array([int(v) for v in re.findall(r"\((-?\d+)\)", block("lam"))], dtype=object).reshape(K, K, T)
t0 = time.time(); cert = lc.build(C.w, ul, lam, T, imax); print("built", round(time.time() - t0), "s", flush=True)
na = len(cert.atoms); lo = np.zeros((na, na), np.int64); hi = np.zeros((na, na), np.int64)
for i in range(1, imax + 1):
    for b in range(K):
        l_, h_, ka = lc.row_bounds(cert, i, b)
        qas = [lc.aidx(K, a, b, i) for a in range(K)]
        lo[np.ix_(qas, ka)] = l_; hi[np.ix_(qas, ka)] = h_
S = float(lc.S)
tab = np.load(XR / f"l2b-cert-cells-s{seed}.npy")          # the kernel-checked statement table (scale 2^20)
bl = np.array([lc.bkt(int(v)) for v in cert.sc["lam20"]])
jgrid = np.arange(T)
def amap(x):
    pv = np.concatenate([x[:, :1], x[:, :-1]], 1); return (jgrid[None] * K + pv) * K + x
def scores(x):
    F = fwd(C, x); u2 = lnz(F["h1"], *C.w.ln[1])[0]
    return (u2 @ C.w.Wq[1]) @ (u2 @ C.w.Wk[1]).transpose(0, 2, 1) / 8 - mech_ln.scores_M(C.R, x)
ii, jj = np.tril_indices(imax + 1); m = ii >= 1; ii, jj = ii[m], jj[m]
X = universe.corpus(C.u, ND, stream=8)[0][:, :T]
cols = {k: [] for k in ("tv", "pd", "cd", "bq", "bm", "mt", "st")}
for s0 in range(0, ND, 200):
    x = X[s0:s0 + 200]; Dv = scores(x); A = amap(x); qa = A[:, ii]; ka = A[:, jj]; tv = np.abs(Dv[:, ii, jj])
    pd = np.maximum(-lo[qa, ka], hi[qa, ka]) / S
    pv = np.concatenate([x[:, :1], x[:, :-1]], 1)
    mt = (pv[:, jj] == x[:, ii]) & (jj[None] >= 1)
    bq = bl[qa]; bk = np.where(jj[None] >= 1, bl[ka], 0)
    cd = tab[ii[None], jj[None], bq, bk, mt.astype(int)] / 2 ** 20
    lamk = np.where(jgrid[None] == 0, 0, np.vectorize(int)(cert.lam[A]))
    mm = (pv[:, None, :] == x[:, :, None]) & (jgrid[None, None, :] >= 1) & (jgrid[None, None, :] <= jgrid[None, :, None])
    mlam = np.where(mm, lamk[:, None, :], -1).max(-1)          # max matched-key lambda per query position, -1 if no match
    m20 = -((-np.maximum(mlam[:, ii], 0)) >> (lc.P - 20))    # lambda at scale 2^20, rounded up (as lamP / the cell index)
    bm = np.where(mlam[:, ii] < 0, -1, np.vectorize(lc.bkt)(m20))
    st = mlam[:, ii] <= 0.2 * S
    for k, v in (("tv", tv), ("pd", pd), ("cd", cd), ("bq", bq), ("bm", bm), ("mt", mt), ("st", st)):
        cols[k].append(np.broadcast_to(v, tv.shape).ravel())
c = {k: np.concatenate(v) for k, v in cols.items()}
assert (c["cd"] >= c["tv"] - 1e-9).all() and (c["pd"] >= c["tv"] - 1e-9).all(), "soundness violation"
names = ["<=0.05", "<=0.1", "<=0.2", "<=0.5", ">0.5"]
def summ(sel):
    n = int(sel.sum())
    if n == 0:
        return dict(n=0)
    return dict(n=n, share=n / len(sel), cell_bound_q=np.quantile(c["cd"][sel], [.1, .5, .9]).tolist(),
                pair_bound_q=np.quantile(c["pd"][sel], [.1, .5, .9]).tolist(), true_err_q=np.quantile(c["tv"][sel], [.5, .99, 1]).tolist(),
                frac_pair_bound_le_1=float((c["pd"][sel] <= 1).mean()), matched_share=float(c["mt"][sel].mean()))
rows = []
for stn, sts in (("S_clean", c["st"]), ("S_broken", ~c["st"])):
    for bq in range(5):
        for bm in range(-1, 5):
            sel = sts & (c["bq"] == bq) & (c["bm"] == bm)
            r = summ(sel)
            if r["n"]:
                rows.append(dict(stratum=stn, query_lam=names[bq], matched_lam="none" if bm < 0 else names[bm], **r))
out = dict(seed=seed, ndocs=ND, n_pairs=len(c["tv"]), violations=0,
           strata={k: summ(v) for k, v in (("all", np.ones_like(c["st"])), ("S_clean", c["st"]), ("S_broken", ~c["st"]))},
           matched={k: summ(v) for k, v in (("matched", c["mt"]), ("unmatched", ~c["mt"]))}, rows=rows)
json.dump(out, open(XR / f"l2b-budget-s{seed}.json", "w"), indent=1)
print(json.dumps(out["strata"]), flush=True)
