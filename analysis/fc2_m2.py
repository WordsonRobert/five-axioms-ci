"""FC2 float twin for rungs M'2 / M'3 (FC_PREREG §4, R2): directional E via rank-16 factor tables.
- The mechanism M' (exact layer 1, read-off layer-2 query) supplies its own intermediates: layer-1 attention a1 (hence h1 projections
  onto fixed directions via (token, position) tables), LN2 sigma per position, its layer-2 attention row and final residual.
- Score gap (net - M'), up to a row constant: (n_h,i - n_R,i)^T A n_j [+ tail_i . k_j for M'2], A = P g2 (Wq/8) Wk^T g2 P. Rank-16 part
  computed exactly from 16 projections; tail |.| <= s17(A) ||n_h,i - n_R,i|| ||n_j||; M'2 also <= ||Etail_i|| kap_k sqrt(d).
- Values r_t.V_j are 8 fixed-direction projections (exact). ||P D|| uses the rank-16 value subspace (tail sigma17(M_V) sqrt(d)).
usage: fc2_m2.py SEED NDOCS RUNG[,RUNG] [STREAM=8] [TAG]"""
import json, sys, time
import numpy as np
exec(open("fc2_rungs.py").read().split("def prefmax_excl")[0])
from fiveax.fc import twin_float as tf
A0 = Pm @ np.diag(g2) @ (w.Wq[1] / 8) @ w.Wk[1].T @ np.diag(g2) @ Pm
Ua, Sa, Vat = np.linalg.svd(A0); al, be, sA, s17 = Ua[:, :16], Vat[:16].T, Sa[:16], Sa[16]
MV = np.diag(g2) @ WvWo @ Pm; Uv_, Sv_, Vv_ = np.linalg.svd(MV); qV = Vv_[:16].T; pV, sV, sV17 = Uv_[:, :16], Sv_[:16], Sv_[16]
kapk = np.linalg.norm(np.diag(g2) @ w.Wk[1], 2)
nEt2 = np.linalg.norm(g2 * ((Estr - Er) @ w.Wk[1].T), axis=-1)      # ||g2 * (Wk Etail_i)||
g1_, b1_ = w.ln[0]; M1v = np.diag(g1_) @ w.Wv[0] @ w.Wo[0] @ Pm; U1_, S1_, _ = np.linalg.svd(M1v)
n0 = lnz(h0, np.ones(d), np.zeros(d))[0]; psi1 = (n0 @ U1_[:, :16]) * S1_[:16]; t1 = 2 * S1_[16] * sq    # Pv1 differences: 16 coords + tail
nR = Pc(R1) / sR[..., None]; nRa = nR @ al; nPR = np.sqrt(np.maximum(sR ** 2 - 1e-5, 0)) * sq      # ||P R1||


def run(x, rung):
    n = len(x); pv = np.concatenate([x[:, :1], x[:, :-1]], 1); jj = np.broadcast_to(np.arange(T), x.shape); At = (pv, x, jj)
    tri = np.tril(np.ones((T, T), bool)); mask = np.broadcast_to(tri, (n, T, T)); VB = lambda q: np.broadcast_to(q[:, None], (n, T) + q.shape[1:])
    f = fwd(C, x); h1 = f["h1"]; s2 = f["s2"]; a1 = f["a1"]                       # mechanism's own layer 1 (exact)
    u2 = lnz(h1, g2, b2)[0]; kx = u2 @ w.Wk[1]; V2 = u2 @ WvWo
    q = {"M2": qM[At] + Er[At], "M3": Q2[At]}[rung]
    sm = np.einsum("nid,njd->nij", q, kx); am = softmax_causal(sm); y = h1 + am @ V2
    nh = Pc(h1) / s2[..., None]
    ua = (nh @ al) - nRa[At]; nb = nh @ be                                          # 16 projections each (tables + a1 in the DSL)
    ctr = np.einsum("nir,njr->nij", ua * sA, nb)
    # ||n_h,i - n_R,i|| <= ||P l_i|| / s_h + ||P R1_i|| |1/s_h - 1/s_R|,  ||P l_i|| <= sum_k a1_ik (nv1_k + nv1_{i-1})
    nk = nv1[x, jj]; nprev = np.concatenate([nk[:, :1], nk[:, :-1]], 1)
    off = a1.copy(); off[:, np.arange(1, T), np.arange(T - 1)] = 0; off[:, 0, 0] = 0
    nPl_tri = (off * nk[:, None, :]).sum(-1) + off.sum(-1) * nprev
    ps = psi1[x, jj]; psprev = np.concatenate([ps[:, :1], ps[:, :-1]], 1)
    lc = np.einsum('nik,nkr->nir', off, ps) - off.sum(-1)[..., None] * psprev
    nPl = np.minimum(nPl_tri, np.linalg.norm(lc, axis=-1) + off.sum(-1) * t1)
    nu = np.minimum(nPl / s2 + nPR[At] * np.abs(1 / s2 - 1 / sR[At]), 2 * sq)
    nnj = np.sqrt(np.maximum(s2 ** 2 - 1e-5, 0)) / s2 * sq                          # ||n_j||
    rho = s17 * nu[:, :, None] * nnj[:, None, :]
    if rung == "M2":
        rho = rho + nEt2[At][:, :, None] * nnj[:, None, :]
    phi = (nh @ pV) * sV                                                             # value coordinates in the rank-16 subspace
    phibar = np.einsum("nij,njr->nir", am, phi)
    nvd = np.linalg.norm(phi[:, None, :, :] - phibar[:, :, None, :], axis=-1) + 2 * sV17 * sq
    vh = V2 @ r                                                                      # 8 fixed directions (exact)
    sy = np.sqrt((Pc(y) ** 2).mean(-1) + 1e-5); m = lnz(y, gf, bf)[0] @ Uc - bf @ Uc
    # joint first-order bound: G_t sigma_x = sum_j (a_j - a'_j) w_tj - m_t rho,  w_tj = vh_tj - m_t g_j / (d sigma_y),
    # g_j = Py.(PV_j - z) from 16 coordinates (Y_r = Py . q_r) plus tail; rho second order (see FC2 notes in PROGRESS)
    Y = Pc(y) @ qV                                                                   # Py . q_r
    gj = np.einsum("nir,nijr->nij", Y, phi[:, None, :, :] - phibar[:, :, None, :])
    nPy = np.sqrt(np.maximum(sy ** 2 - 1e-5, 0)) * sq
    gerr = nPy[..., None] * 2 * sV17 * sq                                            # |Py . tails| <= ||Py|| * 2 sigma17 sqrt(d)
    lo_, hi_ = tf.att_box(sm, ctr - rho, ctr + rho, mask)
    pu = np.where(mask, np.maximum(hi_ - am, 0), 0); pd_ = np.where(mask, np.maximum(am - lo_, 0), 0)
    tv = np.minimum(1.0, np.minimum(pu.sum(-1), pd_.sum(-1))); dev = np.maximum(pu, pd_)
    nPD = np.minimum((pu * nvd).sum(-1), tv * nvd.max(-1)) + np.minimum((pd_ * nvd).sum(-1), tv * nvd.max(-1))
    ds = nPD / sq; sxl = sy - ds; ok = sxl > 0; sxl = np.where(ok, sxl, 1.0)
    Lup = tf.vertex_max(sm + ctr, rho, gj[..., None], mask)[..., 0] - (am * gj).sum(-1) + (dev * gerr).sum(-1)
    Ldn = -tf.vertex_max(sm + ctr, rho, -gj[..., None], mask)[..., 0] - (am * gj).sum(-1) - (dev * gerr).sum(-1)
    Lab = np.maximum(Lup, -Ldn)
    rho2 = Lab * ds / (d * sy * (sy + sxl)) * 2 + nPD ** 2 / (d * (sy + sxl))      # |sigma_x - sigma_y - L/(d sigma_y)|
    wv = vh[:, None] - m[:, :, None, :] * (gj / (d * sy[..., None]))[..., None]
    werr = (np.abs(m) / (d * sy[..., None]))[:, :, None, :] * gerr[..., None]
    sc = sm + ctr
    up = np.minimum(tf.lp_max(wv, lo_, hi_), tf.vertex_max(sc, rho, wv, mask)) - (am[..., None] * wv).sum(-2) + (dev[..., None] * werr).sum(-2)
    dn = -np.minimum(tf.lp_max(-wv, lo_, hi_), tf.vertex_max(sc, rho, -wv, mask)) - (am[..., None] * wv).sum(-2) - (dev[..., None] * werr).sum(-2)
    G = (np.maximum(up, -dn) + np.abs(m) * rho2[..., None]) / sxl[..., None]
    E = np.where(ok, G.max(-1), np.inf)
    parts = dict(attn=np.maximum(up, -dn).max(-1), sigma=(np.abs(m).max(-1) * rho2), tv_box=tv)
    return E, eps(f["logits"], lnz(y, gf, bf)[0] @ w.U), parts


X = universe.corpus(C.u, ND, stream=STREAM)[0][:, :T]
for rung in RUNGS:
    t0 = time.time(); Es, errs, P_ = [], [], {k: [] for k in ("attn", "sigma", "tv_box")}
    for s in range(0, ND, 100):
        E, err, parts = run(X[s:s + 100], rung); Es.append(E[:, cm]); errs.append(err[:, cm])
        for k in P_: P_[k].append(np.asarray(parts[k])[:, cm])
    E = np.concatenate(Es).ravel(); err = np.concatenate(errs).ravel(); P_ = {k: np.concatenate(v).ravel() for k, v in P_.items()}
    out = dict(seed=seed, rung=rung, stream=STREAM, ndocs=ND, n_pairs=int(E.size), violations=int((err > E + 1e-9).sum()),
               max_err_over_E=float((err / E).max()), coverage_05=float((E <= 0.5).mean()), coverage_075=float((E <= 0.75).mean()),
               E_q=[float(v) for v in np.quantile(E, [0.1, 0.5, 0.85, 0.9, 0.99])], err_q=[float(v) for v in np.quantile(err, [0.5, 0.9])],
               parts_median={k: float(np.median(v)) for k, v in P_.items()}, s17_rel=float(s17 / Sa[0]), sV17_rel=float(sV17 / Sv_[0]), seconds=time.time() - t0)
    json.dump(out, open(XR / f"fc2-{rung}-s{seed}{TAG}.json", "w"), indent=1)
    print(rung, json.dumps({k: out[k] for k in ("violations", "max_err_over_E", "coverage_05", "coverage_075", "E_q", "err_q", "parts_median")}), flush=True)
