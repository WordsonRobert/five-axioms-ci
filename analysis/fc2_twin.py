"""FC2 float twin, rung R0 (M with the L2-B pair score intervals, closed-form attention box, LP value bounds, LN_f norm bound).
usage: fc2_twin.py SEED NDOCS PAIRS.npz  -> results/explain/fc2-r0-s{SEED}.json (coverage, violations, slack split)"""
import json, sys, time
import numpy as np
from x_l2_common import *
from fiveax.fc import twin_float as tf

seed, ND, PAIRS = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
C = load(seed); w, R, T, K = C.w, C.R, C.T, C.K; d = 64; t0 = time.time()
Pc = lambda z: z - z.mean(-1, keepdims=True)
g2, b2 = w.ln[1]; gf, bf = w.ln[2]; Uc = w.U - w.U.mean(1, keepdims=True)
r = Pc((gf[:, None] * Uc).T).T                                   # [d, K]  r_t = P(g_f * Uc_t)
WvWo = w.Wv[1] @ w.Wo[1]; Uv = g2[:, None] * (WvWo @ r)          # u_t = g2 * (WvWo r_t)
h0 = w.E[:, None, :] + w.P[None, :T]; v1 = lnz(h0, *w.ln[0])[0] @ w.Wv[0] @ w.Wo[0]      # [K, T, d]
rv1 = v1 @ r; uPv1 = Pc(v1) @ Uv
c1 = Pc(v1).reshape(-1, d).mean(0); nv1 = np.linalg.norm(Pc(v1) - c1, axis=-1)          # [K, T]
R1 = R.R1[:, :, :T]; Vt = R.Vt[:, :, :T]
sR = np.sqrt((Pc(R1) ** 2).mean(-1) + 1e-5); uPR1 = Pc(R1) @ Uv; rVt = Vt @ r
z = Pc(Vt).reshape(-1, d).mean(0); nVt = np.linalg.norm(Pc(Vt) - z, axis=-1)
Pm = np.eye(d) - 1 / d; kap_v = np.linalg.norm(np.diag(g2) @ WvWo @ Pm, 2)
pairs = np.load(PAIRS); plo, phi, aidx, Sc = pairs["lo"] / pairs["S"], pairs["hi"] / pairs["S"], pairs["aidx"], float(pairs["S"])
late = np.array(C.late); cm = np.zeros(T, bool); cm[1:57] = True; cm[late[late < T]] = False


def prefmax_excl(f):
    """out[..., j] = max over k <= j, k != j-1 of f[..., k] (f [..., T]); j = 0 -> f[..., 0]."""
    pm = np.maximum.accumulate(f, -1); out = f.copy()
    out[..., 2:] = np.maximum(pm[..., :-2], f[..., 2:]); return out


def run(x):
    n = len(x); pv = np.concatenate([x[:, :1], x[:, :-1]], 1); jj = np.broadcast_to(np.arange(T), x.shape)
    lam = C.lam[pv, x, jj].copy(); lam[:, 0] = 0
    nk = nv1[x, jj]; nprev = np.concatenate([nk[:, :1], nk[:, :-1]], 1)
    Dn = prefmax_excl(nk) + nprev
    rk = rv1[x, jj]; rprev = np.concatenate([rk[:, :1], rk[:, :-1]], 1)                 # [n, T, K]
    uk = uPv1[x, jj]; uprev = np.concatenate([uk[:, :1], uk[:, :-1]], 1)
    Du = np.maximum(prefmax_excl(uk.transpose(0, 2, 1)).transpose(0, 2, 1) - uprev, -(-prefmax_excl(-uk.transpose(0, 2, 1))).transpose(0, 2, 1) + uprev)
    Rq = np.maximum(prefmax_excl(rk.transpose(0, 2, 1)).transpose(0, 2, 1) - rprev, -(-prefmax_excl(-rk.transpose(0, 2, 1))).transpose(0, 2, 1) + rprev)
    sr = sR[pv, x, jj]; shl = sr - lam * Dn / np.sqrt(d)
    shl = np.where(shl > 0, shl, np.nan)                      # LN2 sigma lower bound not positive: vacuous (nan -> E = inf)
    eta = (lam[..., None] * Du) / shl[..., None] + np.abs(uPR1[pv, x, jj]) * (lam * Dn / (np.sqrt(d) * shl * sr))[..., None]
    # caps valid for any LN2 input: ||n_hat|| <= sqrt(d), so |u_t.(n_hat - n_hat')| <= 2 sqrt(d) ||P u_t||, ||P(V - V')|| <= 2 sqrt(d) kap_v
    eta = np.fmin(np.nan_to_num(eta, nan=np.inf), 2 * np.sqrt(d) * np.linalg.norm(Pc(Uv.T), axis=-1))
    psi = np.fmin(np.nan_to_num(kap_v * 2 * lam * Dn / shl, nan=np.inf), 2 * np.sqrt(d) * kap_v)
    qleak = lam[..., None] * Rq
    vhat = rVt[pv, x, jj]; nvd = nVt[pv, x, jj]
    mp = mparts(C, x); am = mp["aM"]; y = mp["R1"] + am @ mp["Vt"]; sy = np.sqrt((Pc(y) ** 2).mean(-1) + 1e-5)
    m = lnz(y, gf, bf)[0] @ Uc - bf @ Uc; sm = mech_ln.scores_M(R, x)
    A = aidx[pv, x, jj]; tri = np.tril(np.ones((T, T), bool))
    dlo = plo[A[:, :, None], A[:, None, :]]; dhi = phi[A[:, :, None], A[:, None, :]]
    mask = np.broadcast_to(tri, (n, T, T))
    lo_, hi_ = tf.att_box(sm, dlo, dhi, mask)
    nPs = lam * Dn + tf.lp_max(np.broadcast_to(psi[:, None, :, None], (n, T, T, 1)), lo_, hi_)[..., 0]
    VB = lambda q: np.broadcast_to(q[:, None], (n, T) + q.shape[1:])
    E, parts = tf.bound(am, dlo, dhi, sm, mask, VB(vhat), VB(eta), VB(np.zeros_like(eta)), qleak, sy, m, nPs, VB(nvd), d)
    f = fwd(C, x); err = eps(f["logits"], mp["logits"])
    return E, err, parts


X = universe.corpus(C.u, ND, stream=8)[0][:, :T]
Es, errs, P_ = [], [], {k: [] for k in ("attn", "qleak", "sigma", "tv_box")}
for s in range(0, ND, 100):
    E, err, parts = run(X[s:s + 100]); Es.append(E[:, cm]); errs.append(err[:, cm])
    for k in P_: P_[k].append(parts[k][:, cm])
E = np.concatenate(Es).ravel(); err = np.concatenate(errs).ravel(); P_ = {k: np.concatenate(v).ravel() for k, v in P_.items()}
fin = np.isfinite(E)
out = dict(seed=seed, rung="R0", ndocs=ND, n_pairs=int(E.size), violations=int((err > E + 1e-9).sum()), frac_finite=float(fin.mean()),
           coverage_05=float((E <= 0.5).mean()), coverage_075=float((E <= 0.75).mean()),
           E_q=[float(v) for v in np.quantile(np.where(fin, E, 1e9), [0.1, 0.5, 0.85, 0.9])], err_q=[float(v) for v in np.quantile(err, [0.5, 0.9])],
           parts_median={k: float(np.median(v)) for k, v in P_.items()}, seconds=time.time() - t0)
json.dump(out, open(XR / f"fc2-r0-s{seed}.json", "w"), indent=1); print(json.dumps(out, indent=1))
