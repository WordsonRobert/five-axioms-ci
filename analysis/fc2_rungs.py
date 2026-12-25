"""FC2 float twin for rungs R1 (M, tightened: exact structural term STR via rank-16 factors + tail, input-conditional leak bounds, row
common mode removed) and R2 (M'1, M'2, M'3: exact layer 1 inside the mechanism; FC_PREREG §4). Same generic bound as fc2_twin.py.
usage: fc2_rungs.py SEED NDOCS RUNG[,RUNG..] [STREAM=8] [OUT_TAG]   -> results/explain/fc2-{rung}-s{SEED}{tag}.json"""
import json, sys, time
import numpy as np
from x_l2_common import *
from fiveax.fc import twin_float as tf

seed, ND, RUNGS = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3].split(",")
STREAM = int(sys.argv[4]) if len(sys.argv) > 4 else 8; TAG = sys.argv[5] if len(sys.argv) > 5 else ""
C = load(seed); w, R, T, K = C.T and C.w, C.R, C.T, C.K; d = 64; sq = np.sqrt(d)
Pc = lambda z: z - z.mean(-1, keepdims=True); Pm = np.eye(d) - 1 / d
g2, b2 = w.ln[1]; gf, bf = w.ln[2]; Uc = w.U - w.U.mean(1, keepdims=True)
r = Pc((gf[:, None] * Uc).T).T; WvWo = w.Wv[1] @ w.Wo[1]; Uv = g2[:, None] * (WvWo @ r)
h0 = w.E[:, None, :] + w.P[None, :T]; v1 = lnz(h0, *w.ln[0])[0] @ w.Wv[0] @ w.Wo[0]
rv1 = v1 @ r; uPv1 = Pc(v1) @ Uv; c1 = Pc(v1).reshape(-1, d).mean(0); nv1 = np.linalg.norm(Pc(v1) - c1, axis=-1)
R1 = R.R1[:, :, :T]; Vt = R.Vt[:, :, :T]; Q2 = R.Q2[:, :, :T]; K2 = R.K2[:, :, :T]
sR = np.sqrt((Pc(R1) ** 2).mean(-1) + 1e-5); uPR1 = Pc(R1) @ Uv; rVt = Vt @ r
z = Pc(Vt).reshape(-1, d).mean(0); nVt = np.linalg.norm(Pc(Vt) - z, axis=-1)
zk = K2.reshape(-1, d).mean(0); nK2z = np.linalg.norm(K2 - zk, axis=-1); nK2 = np.linalg.norm(K2, axis=-1)
kap_v = np.linalg.norm(np.diag(g2) @ WvWo @ Pm, 2); kap_q = np.linalg.norm(np.diag(g2) @ w.Wq[1], 2) / 8; kap_k = np.linalg.norm(np.diag(g2) @ w.Wk[1], 2)
qM = np.broadcast_to(R.q_tok[None, :, None] + R.q_pos[None, None, :T], (K, K, T, 64)); Estr = Q2 - qM; sh = Estr.shape
U_, S_, V_ = np.linalg.svd(Estr.reshape(-1, d), full_matrices=False); Er = ((U_[:, :16] * S_[:16]) @ V_[:16]).reshape(sh)
import os
ER_RANK = int(os.environ.get("FC_ER_RANK", "0"))     # FC-A3: rule-defined correction Er = E_str V_r V_r^T (V_r stored, 64 x r)
if ER_RANK:
    Vproj = V_[:ER_RANK].T.copy(); Er = ((Estr.reshape(-1, d) @ Vproj) @ Vproj.T).reshape(sh)
nEstr = np.linalg.norm(Estr, axis=-1); nEtail = np.linalg.norm(Estr - Er, axis=-1); nQ2 = np.linalg.norm(Q2, axis=-1)
late = np.array(C.late); cm = np.zeros(T, bool); cm[1:57] = True; cm[late[late < T]] = False
capv = 2 * sq * np.linalg.norm(Pc(Uv.T), axis=-1)


def prefmax_excl(f):
    pm = np.maximum.accumulate(f, -1); out = f.copy(); out[..., 2:] = np.maximum(pm[..., :-2], f[..., 2:]); return out


def leak_parts(x):
    n = len(x); pv = np.concatenate([x[:, :1], x[:, :-1]], 1); jj = np.broadcast_to(np.arange(T), x.shape)
    lam = C.lam[pv, x, jj].copy(); lam[:, 0] = 0
    nk = nv1[x, jj]; Dn = prefmax_excl(nk) + np.concatenate([nk[:, :1], nk[:, :-1]], 1)
    def spread(tab):
        k = tab[x, jj].transpose(0, 2, 1); prev = np.concatenate([k[..., :1], k[..., :-1]], -1)
        return np.maximum(prefmax_excl(k) - prev, prev - (-prefmax_excl(-k))).transpose(0, 2, 1)
    sr = sR[pv, x, jj]; shl = sr - lam * Dn / sq; good = shl > 0; shl = np.where(good, shl, 1.0)
    rel = np.where(good, 2 * lam * Dn / shl, np.inf)                              # bound on ||P h/s_h - P R/s_R||
    eta = np.fmin(np.where(good[..., None], (lam[..., None] * spread(uPv1)) / shl[..., None]
                           + np.abs(uPR1[pv, x, jj]) * (lam * Dn / (sq * shl * sr))[..., None], np.inf), capv)
    psi = np.fmin(kap_v * rel, 2 * sq * kap_v); nq = np.fmin(kap_q * rel, 2 * sq * kap_q); ndk = np.fmin(kap_k * rel, 2 * sq * kap_k)
    return dict(pv=pv, jj=jj, lam=lam, Dn=Dn, eta=eta, psi=psi, nq=nq, ndk=ndk, qleak=lam[..., None] * spread(rv1))


def run(x, rung):
    n = len(x); L = leak_parts(x); pv, jj = L["pv"], L["jj"]; A = (pv, x, jj)
    tri = np.tril(np.ones((T, T), bool)); mask = np.broadcast_to(tri, (n, T, T)); VB = lambda q: np.broadcast_to(q[:, None], (n, T) + q.shape[1:])
    f = fwd(C, x); u2 = lnz(f["h1"], g2, b2)[0]; kx = u2 @ w.Wk[1]; V2 = u2 @ WvWo
    kz = (nK2z[A] + L["ndk"])[:, None, :]                       # ||k_j - z|| bound, keys on axis -1
    if rung == "R1":
        mp = mparts(C, x); am = mp["aM"]; sm = mech_ln.scores_M(R, x); y = mp["R1"] + am @ mp["Vt"]
        ctr = np.einsum("nid,njd->nij", Er[A], K2[A])
        rho = (nQ2[A][:, :, None] * L["ndk"][:, None, :] + L["nq"][:, :, None] * kz + nEtail[A][:, :, None] * nK2[A][:, None, :])
        shared, qleak = False, L["qleak"]
        nPs = L["lam"] * L["Dn"]; psi = L["psi"]; nvd = nVt[A]; eta_m = np.zeros_like(L["eta"])
    else:
        q = {"M1": qM[A], "M2": qM[A] + Er[A], "M3": Q2[A]}[rung]
        sm = np.einsum("nid,njd->nij", q, kx); am = softmax_causal(sm); y = f["h1"] + am @ V2
        if rung == "M1":
            ctr = np.einsum("nid,njd->nij", Er[A], K2[A])
            rho = nEstr[A][:, :, None] * L["ndk"][:, None, :] + nEtail[A][:, :, None] * nK2[A][:, None, :] + L["nq"][:, :, None] * kz
        else:
            ctr = np.zeros((n, T, T)); tail = nEtail[A] if rung == "M2" else 0 * nEtail[A]
            rho = (tail + L["nq"])[:, :, None] * kz
        shared, qleak = True, np.zeros((n, T, K)); nPs = np.zeros((n, T)); psi = L["psi"]; nvd = nVt[A] + L["psi"]; eta_m = L["eta"]
    sy = np.sqrt((Pc(y) ** 2).mean(-1) + 1e-5); m = lnz(y, gf, bf)[0] @ Uc - bf @ Uc
    dlo, dhi = ctr - rho, ctr + rho
    if rung == "R1":
        lo_, hi_ = tf.att_box(sm, dlo, dhi, mask)
        nPs = nPs + tf.lp_max(np.broadcast_to(psi[:, None, :, None], (n, T, T, 1)), lo_, hi_)[..., 0]
    E, parts = tf.bound(am, dlo, dhi, sm, mask, VB(rVt[A]), VB(L["eta"]), VB(eta_m), qleak, sy, m, nPs, VB(nvd), d, shared_values=shared)
    err = eps(f["logits"], lnz(y, gf, bf)[0] @ w.U)
    return E, err, parts


X = universe.corpus(C.u, ND, stream=STREAM)[0][:, :T]
for rung in RUNGS:
    t0 = time.time(); Es, errs, P_ = [], [], {k: [] for k in ("attn", "qleak", "sigma", "tv_box")}
    for s in range(0, ND, 100):
        E, err, parts = run(X[s:s + 100], rung); Es.append(E[:, cm]); errs.append(err[:, cm])
        for k in P_: P_[k].append(np.asarray(parts[k])[:, cm])
    E = np.concatenate(Es).ravel(); err = np.concatenate(errs).ravel(); P_ = {k: np.concatenate(v).ravel() for k, v in P_.items()}
    fin = np.isfinite(E)
    out = dict(seed=seed, rung=rung, stream=STREAM, ndocs=ND, n_pairs=int(E.size), violations=int((err > E + 1e-9).sum()),
               max_err_over_E=float(np.max(err / np.where(fin, E, np.inf))), frac_finite=float(fin.mean()),
               coverage_05=float((E <= 0.5).mean()), coverage_075=float((E <= 0.75).mean()),
               E_q=[float(v) for v in np.quantile(np.where(fin, E, 1e9), [0.1, 0.5, 0.85, 0.9])], err_q=[float(v) for v in np.quantile(err, [0.5, 0.9])],
               parts_median={k: float(np.median(np.where(fin, v, np.nan)[fin])) if fin.any() else None for k, v in P_.items()}, seconds=time.time() - t0)
    json.dump(out, open(XR / f"fc2-{rung}-s{seed}{TAG}.json", "w"), indent=1)
    print(rung, json.dumps({k: out[k] for k in ("violations", "frac_finite", "coverage_05", "coverage_075", "E_q", "err_q", "parts_median")}), flush=True)
