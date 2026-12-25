"""A10 L2-B certificate (Lean-checker mirror, fiveax/explain/l2b_cert.py): build, then validate the pair bounds against exact network
scores (stream-8 random contexts, D1 adversarial contexts, hill climb) and write the cell table. Source of truth for layer 1: the A8 Lean
data (D0_ul, D0_lam parsed from lean/FiveAxioms/A8/Data.lean). usage: x_l2b_cert.py SEED NDOCS [hill]"""
import os
import json, re, sys, time
import numpy as np
from x_l2_common import *
from fiveax.explain import l2b_cert as lc, mech_ln

seed = int(sys.argv[1]); ND = int(sys.argv[2]); HILL = "hill" in sys.argv[3:]
C = load(seed); T, K = C.T, C.K; imax = 56
src = (ROOT / ("lean/FiveAxioms/A8/Data.lean" if seed == 0 else f"lean/FiveAxioms/A8/S{seed}/Data.lean")).read_text()
def block(name):
    m = re.search(rf"noncomputable def D{seed}_{name} : [^\n]*:=\n(.*?)\n\n", src, re.S); return m.group(1)
ul = {}; vals = [(int(a), int(b)) for a, b in re.findall(r"X\.Iv\.mk \((-?\d+)\) \((-?\d+)\)", block("ul"))]
assert len(vals) == K * T * 64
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
    if i % 8 == 0:
        print("row", i, round(time.time() - t0), "s", flush=True)
S = float(lc.S); out = dict(seed=seed, method="L2-B checker mirror (addendum K)", imax=imax, build_seconds=time.time() - t0)
jgrid = np.arange(T)
def amap(x):
    pv = np.concatenate([x[:, :1], x[:, :-1]], 1); return (jgrid[None] * K + pv) * K + x
def scores(x):
    F = fwd(C, x); u2 = lnz(F["h1"], *C.w.ln[1])[0]
    return (u2 @ C.w.Wq[1]) @ (u2 @ C.w.Wk[1]).transpose(0, 2, 1) / 8 - mech_ln.scores_M(C.R, x)
ii, jj = np.tril_indices(imax + 1); m = ii >= 1; ii, jj = ii[m], jj[m]
def check(x):
    Dv = scores(x); A = amap(x); qa = A[:, ii]; ka = A[:, jj]; tv = Dv[:, ii, jj]
    l_, h_ = lo[qa, ka] / S, hi[qa, ka] / S
    viol = (tv > h_ + 1e-9) | (tv < l_ - 1e-9)
    return tv.size, int(viol.sum()), float(np.max(np.maximum(tv - h_, l_ - tv))), np.abs(tv), np.maximum(-l_, h_), qa, ka
X = universe.corpus(C.u, ND, stream=8)[0][:, :T]; tot = viol = 0; worst = -1e9; tvs = []; Ds = []; strat = []
for s0 in range(0, ND, 200):
    n_, v_, w_, tv, Dv, qa, ka = check(X[s0:s0 + 200]); tot += n_; viol += v_; worst = max(worst, w_); tvs.append(tv.ravel()); Ds.append(Dv.ravel())
    x = X[s0:s0 + 200]; pv = np.concatenate([x[:, :1], x[:, :-1]], 1)
    lamk = np.where(jgrid[None] == 0, 0, np.vectorize(int)(cert.lam[amap(x)]))
    mt = (pv[:, None, :] == x[:, :, None]) & (jgrid[None, None, :] >= 1)
    mlam = np.where(mt, lamk[:, None, :], 0).max(-1)            # max matched-key lambda per query position (scale 2^20)
    strat.append(np.broadcast_to(mlam[:, ii] <= 0.2 * S, tv.shape).ravel())
tvs = np.concatenate(tvs); Ds = np.concatenate(Ds); strat = np.concatenate(strat)
def summ(sel):
    return dict(n=int(sel.sum()), true_err_q=np.quantile(tvs[sel], [.5, .9, .99, 1]).tolist(), delta_q=np.quantile(Ds[sel], [.1, .5, .9]).tolist(),
                frac_delta_le={str(t): float((Ds[sel] <= t).mean()) for t in (0.25, 0.5, 1, 2)})
out["random"] = dict(n_pairs=tot, violations=viol, max_excess=worst, all=summ(np.ones_like(strat)), S_clean=summ(strat), S_broken=summ(~strat))
print("random", json.dumps(out["random"]), flush=True)
adv = np.array(json.load(open(XR / f"l2-adv-s{seed}.json"))["contexts"])
n_, v_, w_, tv, Dv, _, _ = check(adv); out["adversarial"] = dict(n_pairs=n_, violations=v_, max_excess=w_, true_err_max=float(tv.max()), delta_q=np.quantile(Dv, [.1, .5, .9]).tolist())
print("adversarial", out["adversarial"], flush=True)
if HILL:
    rng = np.random.default_rng(5); cur = rng.integers(0, K, (200, T))
    def sc(x):
        Dv = scores(x); A = amap(x); tv = Dv[:, ii, jj]
        return np.max(np.maximum(tv - hi[A[:, ii], A[:, jj]] / S, lo[A[:, ii], A[:, jj]] / S - tv), 1)
    val = sc(cur)
    for r in range(40):
        prop = np.repeat(cur, 20, 0); k = rng.integers(0, T, len(prop)); prop[np.arange(len(prop)), k] = rng.integers(0, K, len(prop))
        pv_ = sc(prop).reshape(200, 20); j = pv_.argmax(1); b = pv_[np.arange(200), j]; imp = b > val
        cur[imp] = prop.reshape(200, 20, T)[np.arange(200), j][imp]; val = np.where(imp, b, val)
    out["hill"] = dict(max_excess=float(val.max()), violations=int((val > 1e-9).sum()))
    print("hill", out["hill"], flush=True)
# cell table Δ̂[i, j, B(λ_i), B(λ_j), matched] = max over atom pairs of max(-lo, hi)
Dm = -((-np.maximum(-lo, hi)) >> (lc.P - 20)); tab = np.full((imax + 1, imax + 1, 5, 5, 2), -1, np.int64)
bl = np.array([lc.bkt(int(v)) for v in cert.sc["lam20"]])
for i in range(1, imax + 1):
    for a in range(K):
        for b in range(K):
            q = lc.aidx(K, a, b, i)
            for j in range(i + 1):
                for a2 in range(K):
                    for b2 in range(K):
                        if j == 0 and a2 != b2:
                            continue
                        k = lc.aidx(K, a2, b2, j); mt = int(j >= 1 and a2 == b)
                        cell = (i, j, bl[q], bl[k] if j >= 1 else 0, mt)
                        tab[cell] = max(tab[cell], Dm[q, k])
valid = tab >= 0
out["cell_table_quantiles"] = np.quantile(tab[valid] / 2 ** 20, [.1, .5, .9]).tolist()
out["cell_frac_le"] = {str(t): float((tab[valid] / 2 ** 20 <= t).mean()) for t in (0.5, 1, 2)}
out["n_vacuous_atoms"] = int((~cert.sc["good"]).sum())
np.save(XR / f"l2b-cert-cells-s{seed}.npy", tab)
if os.environ.get("L2B_PAIRS"):      # 260 MB intermediate, not kept in results/
    np.save(os.environ["L2B_PAIRS"], np.stack([lo, hi]))
json.dump(out, open(XR / f"l2b-cert-s{seed}.json", "w"), indent=1)
print(json.dumps({k: v for k, v in out.items() if k != "random"}))
