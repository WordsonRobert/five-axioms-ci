"""FC2 diagnostic: the best coverage ANY interval-box E of the frozen architecture (attention box + LP values + LN_f norm bound) could reach,
using oracle interval widths (true per-key score deviation from the row midrange, true value-projection errors, true ||P D||).
Not sound as an E (uses the network); an upper bound on what the architecture can deliver. usage: fc2_oracle.py SEED NDOCS"""
import json, sys
import numpy as np
exec(open("fc2_rungs.py").read().split("def run(")[0])
from fiveax.fc import twin_float as tf


def oracle(x, rung):
    n = len(x); pv = np.concatenate([x[:, :1], x[:, :-1]], 1); jj = np.broadcast_to(np.arange(T), x.shape); A = (pv, x, jj)
    tri = np.tril(np.ones((T, T), bool)); mask = np.broadcast_to(tri, (n, T, T)); VB = lambda q: np.broadcast_to(q[:, None], (n, T) + q.shape[1:])
    f = fwd(C, x); u2 = lnz(f["h1"], g2, b2)[0]; kx = u2 @ w.Wk[1]; V2 = u2 @ WvWo; qn = u2 @ w.Wq[1] / 8
    sn = np.einsum("nid,njd->nij", qn, kx)
    if rung == "M":
        mp = mparts(C, x); am = mp["aM"]; sm = mech_ln.scores_M(R, x); y = mp["R1"] + am @ mp["Vt"]; vh = rVt[A]; vtrue = V2 @ r
        eta = np.abs(vtrue - vh); shared = False; qleak = np.abs((f["h1"] - mp["R1"]) @ r)
    else:
        q = {"M1": qM[A], "M2": qM[A] + Er[A], "M3": Q2[A]}[rung]
        sm = np.einsum("nid,njd->nij", q, kx); am = softmax_causal(sm); y = f["h1"] + am @ V2; vh = V2 @ r
        eta = np.zeros_like(vh); shared = True; qleak = np.zeros((n, T, K))
    dev = np.where(mask, sn - sm, np.nan); mid = 0.5 * (np.nanmax(dev, -1) + np.nanmin(dev, -1))[..., None]
    rho = np.where(mask, np.abs(sn - sm - mid), 0); dlo, dhi = mid - rho, mid + rho
    x2 = f["h2"]; nPD = np.linalg.norm(Pc(x2 - y), axis=-1)
    sy = np.sqrt((Pc(y) ** 2).mean(-1) + 1e-5); m = lnz(y, gf, bf)[0] @ Uc - bf @ Uc
    E, parts = tf.bound(am, dlo, dhi, sm, mask, VB(vh), VB(eta), VB(np.zeros_like(eta)), qleak, sy, m, nPD, np.zeros((n, T, T)), d, shared_values=shared)
    return E, eps(f["logits"], lnz(y, gf, bf)[0] @ w.U)


X = universe.corpus(C.u, ND, stream=8)[0][:, :T]; out = {}
for rung in ("M", "M1", "M2", "M3"):
    Es, errs = [], []
    for s in range(0, ND, 100):
        E, err = oracle(X[s:s + 100], rung); Es.append(E[:, cm]); errs.append(err[:, cm])
    E = np.concatenate(Es).ravel(); err = np.concatenate(errs).ravel()
    out[rung] = dict(violations=int((err > E + 1e-9).sum()), coverage_05=float((E <= 0.5).mean()), E_q=[float(v) for v in np.quantile(E, [0.5, 0.85, 0.9])],
                     err_q=[float(v) for v in np.quantile(err, [0.5, 0.85])])
    print(rung, out[rung], flush=True)
json.dump(dict(seed=seed, ndocs=ND, stream=8, note="oracle widths; not a sound E", rungs=out), open(XR / f"fc2-oracle-s{seed}.json", "w"), indent=1)
