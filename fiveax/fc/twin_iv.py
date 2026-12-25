"""FC2 outward-rounded twin of E for rung M'2 / M'3 (same formulas as analysis/fc2_m2.py, every real enclosed in a float64 interval,
fiveax/fc/iv.py). Exact-identity quantities (read-off R1, n_R, the E_str tail) are recomputed from the weights in interval arithmetic.
Rank-16 factors are the float SVD factors taken as exact dyadic tables. Every tail constant is certified by an interval Cholesky
op-norm certificate, and the orthonormality defect of the coordinate frames is certified the same way. Returns, per (context, position),
an interval containing E (whose upper end is the sound bound) and an interval containing the true error."""
from __future__ import annotations
from typing import Any
import numpy as np
from fiveax.fc import iv
from fiveax.fc.iv import I

D = 64; SQ = 8.0; EPS = 1e-5
MARGIN = 1 + 1e-10


def ln_iv(x: I, g: Any = None, b: Any = None) -> tuple[I, I, I]:
    """LayerNorm over the last axis: returns (output, sigma, normalised n = P x / sigma)."""
    mu = x.sum(-1) * (1.0 / D); xc = x - I(mu.lo[..., None], mu.hi[..., None])
    var = iv.sq(xc).sum(-1) * (1.0 / D); sig = iv.sqrt(var + EPS)
    n = xc / I(sig.lo[..., None], sig.hi[..., None])
    out = n if g is None else n * iv.pt(g) + iv.pt(b)
    return out, sig, n


def softmax_iv(s: I, mask: Any) -> I:
    c = np.where(mask, s.hi, -np.inf).max(-1, keepdims=True)
    e = iv.exp(s - I(c)); e = I(np.where(mask, e.lo, 0.0), np.where(mask, e.hi, 0.0))
    t = e.sum(-1); return e / I(t.lo[..., None], t.hi[..., None])


def ex(x: I, ax: int = -1) -> I:
    return I(np.expand_dims(x.lo, ax), np.expand_dims(x.hi, ax))


class Tables:
    def __init__(self, w: Any, R: Any, T: int, qtab: Any, Er: Any, al: Any, be: Any, sA: Any, pV: Any, sV: Any, qV: Any, U1: Any, S1: Any, Q1: Any,
                 s17: float, sV17: float, s117: float, r: Any, Vp: Any = None):
        self.w, self.R, self.T, self.qtab, self.Er, self.al, self.be, self.sA = w, R, T, qtab, Er, al, be, sA
        self.pV, self.sV, self.qV, self.U1, self.S1, self.Q1, self.r = pV, sV, qV, U1, S1, Q1, r
        self.s17, self.sV17, self.s117 = s17, sV17, s117
        P = np.eye(D) - 1 / D; g2, b2 = w.ln[1]
        h0 = iv.pt(w.E)[:, None, :] + iv.pt(w.P[:T])[None]                                   # [K, T, d]
        u1, _, n0 = ln_iv(h0, *w.ln[0]); v1 = iv.matmul(iv.matmul(u1, w.Wv[0]), w.Wo[0])
        self.h0, self.v1, self.n0 = h0, v1, n0
        K = w.E.shape[0]; R1 = I(np.zeros((K, K, T, D)), np.zeros((K, K, T, D)))
        R1lo, R1hi = R1.lo, R1.hi
        for j in range(T):
            for a in range(K):
                vv = v1[a, max(j - 1, 0)]
                x = h0[:, j] + I(vv.lo[None], vv.hi[None])                                  # b varies on axis 0
                R1lo[a, :, j], R1hi[a, :, j] = x.lo, x.hi
        _, self.sR, self.nR = ln_iv(R1)
        self.nRa = iv.matmul(self.nR, al)
        qR = iv.matmul(self.nR * iv.pt(g2) + iv.pt(b2), w.Wq[1]) * (1 / 8)                  # exact q(R1)
        if Vp is None:                                   # FC3-frozen M'2: stored float tables q_tok + q_pos and Er
            self.qiv = iv.pt(qtab); self.Eriv = iv.pt(Er)
        else:                                            # FC-A3: q_tok, q_pos (Lean L2W.qtok / qpos) and Er = E_str Vp Vp^T from the weights
            K_, T_ = qR.shape[0], qR.shape[2]
            qpos = qR.sum(0).sum(0) * (1.0 / (K_ * K_))                                  # [T, d]
            tot = qR.sum(0).sum(0).sum(0) * (1.0 / (K_ * K_ * T_))                       # [d]
            qtok = qR.sum(0).sum(1) * (1.0 / (K_ * T_)) - I(tot.lo[None], tot.hi[None])  # [K(b), d]
            self.qiv = I(qtok.lo[None, :, None, :], qtok.hi[None, :, None, :]) + I(qpos.lo[None, None], qpos.hi[None, None])
            self.qiv = I(np.broadcast_to(self.qiv.lo, qR.shape).copy(), np.broadcast_to(self.qiv.hi, qR.shape).copy())
            self.Eriv = iv.matmul(iv.matmul(qR - self.qiv, Vp), Vp.T)
        Et = qR - self.qiv - self.Eriv
        v = iv.matmul(Et, w.Wk[1].T) * iv.pt(g2); self.nEt2 = iv.sqrt_nn(iv.sq(v).sum(-1))
        self.nPR = iv.sqrt(iv.maximum(iv.sq(self.sR) - EPS, iv.pt(0.0) * self.sR) * 64.0)
        self.psi1 = iv.matmul(n0, U1[:, :16]) * iv.pt(S1[:16])
        Pv1 = v1 - ex(v1.sum(-1) * (1.0 / D)); c1 = Pv1.mid().reshape(-1, D).mean(0)
        self.nv1 = iv.sqrt_nn(iv.sq(Pv1 - iv.pt(c1)).sum(-1))                      # triangle-bound norms (any fixed centre)
        # certificates
        Wq, Wk, WvWo = w.Wq[1], w.Wk[1], w.Wv[1] @ w.Wo[1]
        A0 = iv.matmul(iv.matmul(iv.matmul(iv.pt(P * g2[None, :]), Wq * (1 / 8)), Wk.T), np.diag(g2) @ P)
        At = iv.pt((al * sA) @ be.T); self.cert_A = iv.opnorm_cert(A0 - At, s17 * MARGIN)
        WvWo_iv = iv.matmul(iv.pt(w.Wv[1]), w.Wo[1]); MV = iv.matmul(iv.pt(g2[:, None]) * WvWo_iv, P)
        self.cert_V = iv.opnorm_cert(MV - iv.pt((pV * sV) @ qV.T), sV17 * MARGIN)
        g1 = w.ln[0][0]; M1 = iv.matmul(iv.pt(g1[:, None]) * iv.matmul(iv.pt(w.Wv[0]), w.Wo[0]), P)
        self.cert_1 = iv.opnorm_cert(M1 - iv.pt((U1[:, :16] * S1[:16]) @ Q1.T), s117 * MARGIN)
        self.orthV = 1 + 1e-9; self.orth1 = 1 + 1e-9
        def G(Q: Any) -> bool:                                                            # ||Q||_op^2 <= 1 + 1e-9
            return iv.opnorm_cert(iv.pt(Q), float(np.sqrt(1 + 1e-9)))
        self.cert_orth = G(qV) and G(Q1)
        self.s17c, self.sV17c, self.s117c = s17 * MARGIN, sV17 * MARGIN, s117 * MARGIN
        self.certified = bool(self.cert_A and self.cert_V and self.cert_1 and self.cert_orth)


def vertex_up(s: Any, rho: Any, w: Any, mask: Any) -> Any:
    """rigorous upper bound on max over delta in prod[-rho, rho] of sum softmax(s + delta)_j w_j, for point s, rho, w (float arrays).
    The maximiser is a threshold vertex in descending-w order (exact for these points); each vertex value is enclosed by intervals."""
    mx = np.where(mask, s + rho, -np.inf).max(-1, keepdims=True)
    ep = iv.exp(I(s + rho - mx)); em = iv.exp(I(s - rho - mx))
    ep = I(np.where(mask, ep.lo, 0), np.where(mask, ep.hi, 0)); em = I(np.where(mask, em.lo, 0), np.where(mask, em.hi, 0))
    o = np.argsort(-np.where(mask[..., None], w, -np.inf), axis=-2)
    ws = np.take_along_axis(np.where(mask[..., None], w, 0.0), o, -2)
    def tk(a: Any) -> Any:
        return np.take_along_axis(np.broadcast_to(a[..., None], w.shape), o, -2)
    epl, eph, eml, emh = tk(ep.lo), tk(ep.hi), tk(em.lo), tk(em.hi)
    # num_k = sum_{top k} ep w + sum_rest em w ; den_k likewise ; bound num/den above using interval prefix sums
    def csum(a: Any) -> Any:
        return np.concatenate([np.zeros_like(a[..., :1, :]), np.cumsum(a, -2)], -2)
    g = (w.shape[-2] + 2) * iv.U * 4
    pw_lo, pw_hi = np.minimum(epl * ws, eph * ws), np.maximum(epl * ws, eph * ws)
    mw_lo, mw_hi = np.minimum(eml * ws, emh * ws), np.maximum(eml * ws, emh * ws)
    num_hi = csum(pw_hi) + (mw_hi.sum(-2, keepdims=True) - csum(mw_lo))
    num_lo = csum(pw_lo) + (mw_lo.sum(-2, keepdims=True) - csum(mw_hi))
    den_lo = csum(epl) + (eml.sum(-2, keepdims=True) - csum(emh)); den_hi = csum(eph) + (emh.sum(-2, keepdims=True) - csum(eml))
    scale = np.abs(pw_hi).sum(-2, keepdims=True) + np.abs(mw_hi).sum(-2, keepdims=True) + np.abs(mw_lo).sum(-2, keepdims=True) + np.abs(pw_lo).sum(-2, keepdims=True)
    num_hi = num_hi + g * scale; num_lo = num_lo - g * scale
    dsc = eph.sum(-2, keepdims=True) + emh.sum(-2, keepdims=True); den_lo = den_lo - g * dsc; den_hi = den_hi + g * dsc
    den_lo = np.maximum(den_lo, 1e-300)
    f = np.where(num_hi >= 0, num_hi / den_lo, num_hi / den_hi)
    return iv.up(iv.up(f) * (1 + 1e-15)).max(-2)


def lp_up(w: Any, lo: Any, hi: Any) -> Any:
    """rigorous upper bound on max sum a_j w_j, lo <= a <= hi, sum a = 1 (points), via LP duality: for any lam,
    opt <= lam + sum_j max(hi_j (w_j - lam), lo_j (w_j - lam)). lam = the greedy breakpoint value."""
    o = np.argsort(-w, axis=-2); ws = np.take_along_axis(w, o, -2)
    cap = np.take_along_axis(np.broadcast_to((hi - lo)[..., None], w.shape), o, -2)
    slack = 1.0 - lo.sum(-1)[..., None, None]; before = np.cumsum(cap, -2) - cap
    k = np.clip(((before < slack) & (cap > 0)).sum(-2) - 1, 0, w.shape[-2] - 1)
    lam = np.take_along_axis(ws, k[..., None, :], -2)
    dlt = I(w) - I(lam)
    t = iv.maximum(dlt * iv.pt(hi[..., None]), dlt * iv.pt(lo[..., None]))
    return (I(lam[..., 0, :]) + t.sum(-2)).hi


def E_iv(x: Any, tb: Tables, C: Any, rung: str, cm: Any) -> tuple[Any, Any, Any]:
    """intervals for E and for the true error at every (context, position); entries outside cm are not meaningful."""
    w, T, K = C.w, C.T, C.K; n = len(x); g2, b2 = w.ln[1]; gf, bf = w.ln[2]
    pv = np.concatenate([x[:, :1], x[:, :-1]], 1); jj = np.broadcast_to(np.arange(T), x.shape); At = (pv, x, jj)
    tri = np.tril(np.ones((T, T), bool)); mask = np.broadcast_to(tri, (n, T, T))
    # mechanism's own layer 1 (exact computation, enclosed)
    h0 = tb.h0[x, jj]; u1, _, _ = ln_iv(h0, *w.ln[0])
    q1 = iv.matmul(u1, w.Wq[0]); k1 = iv.matmul(u1, w.Wk[0]); v1 = iv.matmul(iv.matmul(u1, w.Wv[0]), w.Wo[0])
    a1 = softmax_iv(iv.bmm(q1, k1, "nid,njd->nij") * (1 / 8), mask)
    h1 = h0 + iv.bmm(I(np.moveaxis(a1.lo, -1, -1), np.moveaxis(a1.hi, -1, -1)), I(v1.lo.transpose(0, 2, 1), v1.hi.transpose(0, 2, 1)), "nij,ndj->nid")
    u2, s2, nh = ln_iv(h1, g2, b2); kx = iv.matmul(u2, w.Wk[1]); V2 = iv.matmul(iv.matmul(u2, w.Wv[1]), w.Wo[1])
    q = tb.qiv[At] + tb.Eriv[At] if rung == "M2" else tb.qiv[At]
    sm = iv.bmm(q, kx, "nid,njd->nij"); am = softmax_iv(sm, mask)
    y = h1 + iv.bmm(am, I(V2.lo.transpose(0, 2, 1), V2.hi.transpose(0, 2, 1)), "nij,ndj->nid")
    ua = iv.matmul(nh, tb.al) - tb.nRa[At]; nb = iv.matmul(nh, tb.be)
    ctr = iv.bmm(ua * iv.pt(tb.sA), nb, "nir,njr->nij")
    # ||n_h - n_R|| bound
    off_lo, off_hi = a1.lo.copy(), a1.hi.copy(); ii = np.arange(1, T)
    off_lo[:, ii, ii - 1] = 0; off_hi[:, ii, ii - 1] = 0; off_lo[:, 0, 0] = 0; off_hi[:, 0, 0] = 0; off = I(off_lo, off_hi)
    ps = tb.psi1[x, jj]; psp = I(np.concatenate([ps.lo[:, :1], ps.lo[:, :-1]], 1), np.concatenate([ps.hi[:, :1], ps.hi[:, :-1]], 1))
    msum = off.sum(-1)
    lc = iv.bmm(off, ps, "nik,nkr->nir") - ex(msum) * psp
    nPl = iv.sqrt_nn(iv.sq(lc).sum(-1)) * np.sqrt(tb.orth1) + msum * (2 * tb.s117c * SQ)
    nk = tb.nv1[x, jj]; nkp = I(np.concatenate([nk.lo[:, :1], nk.lo[:, :-1]], 1), np.concatenate([nk.hi[:, :1], nk.hi[:, :-1]], 1))
    nPl_tri = (off * ex(nk, 1)).sum(-1) + msum * nkp
    nPl = iv.minimum(nPl, nPl_tri)
    sR = tb.sR[At]; nu = nPl / s2 + tb.nPR[At] * iv.absv(1.0 / s2 - 1.0 / sR)
    nu = iv.minimum(nu, iv.pt(np.full(nu.shape, 2 * SQ)))
    nnj = iv.sqrt(iv.maximum(iv.sq(s2) - EPS, iv.pt(np.zeros(s2.shape)))) / s2 * SQ
    rho = ex(nu * tb.s17c, -1) * ex(nnj, -2)
    if rung == "M2":
        rho = rho + ex(tb.nEt2[At], -1) * ex(nnj, -2)
    phi = iv.matmul(nh, tb.pV) * iv.pt(tb.sV)
    phibar = iv.bmm(am, I(phi.lo.transpose(0, 2, 1), phi.hi.transpose(0, 2, 1)), "nij,nrj->nir")
    dphi = ex(phi, 1) - ex(phibar, 2)
    nvd = iv.sqrt_nn(iv.sq(dphi).sum(-1)) * np.sqrt(tb.orthV) + 2 * tb.sV17c * SQ
    r = tb.r; vh = iv.matmul(V2, r)
    yc = y - ex(y.sum(-1) * (1.0 / D)); sy = iv.sqrt(iv.sq(yc).sum(-1) * (1.0 / D) + EPS)
    Uc = w.U - w.U.mean(1, keepdims=True)
    m = iv.matmul(yc / ex(sy) * iv.pt(gf), Uc)
    Y = iv.matmul(yc, tb.qV)
    gj = (ex(Y, 2) * dphi).sum(-1)
    nPy = iv.sqrt(iv.maximum(iv.sq(sy) - EPS, iv.pt(np.zeros(sy.shape))) * 64.0)
    gerr = nPy * (2 * tb.sV17c * SQ)
    # attention box (outer, points)
    sc = sm + ctr
    # attention box in intervals: scores in [sp - rp, sp + rp] (row constant dropped)
    sp = sc.mid(); rp = iv.up(rho.hi + np.maximum(sc.hi - sp, sp - sc.lo))
    mx = np.where(mask, sp + rp, -np.inf).max(-1, keepdims=True)
    Alo = iv.exp(I(sp - rp - mx)); Ahi = iv.exp(I(sp + rp - mx))
    Alo = I(np.where(mask, Alo.lo, 0), np.where(mask, Alo.hi, 0)); Ahi = I(np.where(mask, Ahi.lo, 0), np.where(mask, Ahi.hi, 0))
    Slo, Shi = Alo.sum(-1), Ahi.sum(-1)
    hiA = Ahi / (Ahi + ex(Slo) - Alo + I(np.where(mask, 0.0, 1.0)))          # masked keys: dummy positive denominator
    loA = Alo / (Alo + ex(Shi) - Ahi + I(np.where(mask, 0.0, 1.0)))
    hi_ = np.minimum(np.where(mask, hiA.hi, 0.0), 1.0); lo_ = np.maximum(np.where(mask, loA.lo, 0.0), 0.0)
    pu = np.where(mask, np.maximum(hi_ - am.lo, 0), 0); pd_ = np.where(mask, np.maximum(am.hi - lo_, 0), 0)
    tv = np.minimum(1.0, np.minimum(pu.sum(-1), pd_.sum(-1)) * (1 + 1e-12)); dev = np.maximum(pu, pd_) * (1 + 1e-12)
    nvh = nvd.hi
    nPD = np.minimum((pu * nvh).sum(-1), tv * nvh.max(-1)) + np.minimum((pd_ * nvh).sum(-1), tv * nvh.max(-1)); nPD = iv.up(nPD * (1 + 1e-12))
    ds = I(nPD) / SQ; sxl = sy - ds; ok = sxl.lo > 0; sxl = I(np.where(ok, sxl.lo, 1.0), np.where(ok, sxl.hi, 1.0))
    base = (am * gj).sum(-1)
    Lup = I(vertex_up(sp, rp, gj.hi[..., None], mask)[..., 0]) - base + I((dev * gerr.hi[..., None]).sum(-1) * (1 + 1e-12))
    Ldn = I(vertex_up(sp, rp, -gj.lo[..., None], mask)[..., 0]) + base + I((dev * gerr.hi[..., None]).sum(-1) * (1 + 1e-12))
    Lab = iv.maximum(Lup, Ldn)                                       # Ldn here is the bound on -(min) i.e. -(Ldn_float)
    rho2 = Lab * ds / (sy * (sy + sxl) * D) * 2.0 + I(nPD) * I(nPD) / ((sy + sxl) * D)
    wv = ex(vh, 1) - ex(m, 2) * ex(gj / ex(sy * D), -1)
    werr = (iv.absv(m) / ex(sy * D)).hi[:, :, None, :] * gerr.hi[:, :, None, None]
    basew = (ex(am, -1) * wv).sum(-2)
    upv = np.minimum(lp_up(wv.hi, lo_, hi_), vertex_up(sp, rp, wv.hi, mask)); dnv = np.minimum(lp_up(-wv.lo, lo_, hi_), vertex_up(sp, rp, -wv.lo, mask))
    up_ = I(upv) - basew + I((dev[..., None] * werr).sum(-2) * (1 + 1e-12))
    dn_ = I(dnv) + basew + I((dev[..., None] * werr).sum(-2) * (1 + 1e-12))
    G = (iv.maximum(up_, dn_) + iv.absv(m) * ex(rho2)) / ex(sxl)
    E = iv.imax(G, -1); E = I(np.where(ok, E.lo, np.inf), np.where(ok, E.hi, np.inf))
    # true error interval: centred l-inf of net logits - mechanism logits (network's own query; enclosed)
    qn = iv.matmul(u2, w.Wq[1]) * (1 / 8); an = softmax_iv(iv.bmm(qn, kx, "nid,njd->nij"), mask)
    x2 = h1 + iv.bmm(an, I(V2.lo.transpose(0, 2, 1), V2.hi.transpose(0, 2, 1)), "nij,ndj->nid")
    lnx, _, _ = ln_iv(x2, gf, bf); lny, _, _ = ln_iv(y, gf, bf)
    diff = iv.matmul(lnx - lny, Uc)
    err = iv.imax(iv.absv(diff), -1)
    return E, err, ok
