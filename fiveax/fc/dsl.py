"""FC-DEF-E evaluator in the fixed DSL (FC_PREREG §3). Rung M'2.

E reads only:
  * M''s own intermediates at the context (counted in DL(M')): layer-1 attention a1 [T,T], LN2 sigma s2 [T], layer-2 score row sm
    [T,T] and attention am [T,T], LN_f sigma sy [T], logits m [T,K] (centred, LN_f bias term removed);
  * tokens / positions of the context;
  * evaluation tables (DslTables): point rationals with one certified radius per table, keyed by query/key (token, position) or by
    atom (x_{j-1}, x_j, j), and rank <= 16 factor tables.
Operations: + - * / min max |.|, enclosed exp / sqrt, sorting <= T keys, dot products of length <= 16 (and length-T mixing sums).
There is no length-64 operation in this file. Every real is an outward-rounded interval (fiveax/fc/iv.py); the upper end of the
returned E is the bound."""
from __future__ import annotations
from typing import Any
import numpy as np
from fiveax.fc import iv
from fiveax.fc.iv import I
from fiveax.fc.twin_iv import vertex_up, lp_up

D = 64; SQ = 8.0; EPS = 1e-5


def ex(x: I, ax: int = -1) -> I:
    return I(np.expand_dims(x.lo, ax), np.expand_dims(x.hi, ax))


def tab(t: dict[str, Any], key: Any) -> I:
    """table lookup: point value widened by the table's certified radius."""
    p = t["p"][key]; return I(iv.dn(p - t["r"]), iv.up(p + t["r"]))


def shift(z: I) -> I:
    """value at the previous position (position 0 maps to itself)."""
    return I(np.concatenate([z.lo[:, :1], z.lo[:, :-1]], 1), np.concatenate([z.hi[:, :1], z.hi[:, :-1]], 1))


def h1proj(tb: dict[str, Any], f: str, x: Any, jj: Any, a1: I) -> I:
    """h1_j . u for the frame f at every position: H_f(x_j, j) + sum_k a1_jk V_f(x_k, k)  (length-T mix of <= 16-vectors)."""
    return tab(tb["H_" + f], (x, jj)) + iv.bmm(a1, tab(tb["V_" + f], (x, jj)), "njk,nkr->njr")


def E_dsl(x: Any, tb: dict[str, Any], mi: dict[str, I]) -> I:
    a1, s2, sm, am, sy, m = mi["a1"], mi["s2"], mi["sm"], mi["am"], mi["sy"], mi["m"]
    n, T = x.shape; pv = np.concatenate([x[:, :1], x[:, :-1]], 1); jj = np.broadcast_to(np.arange(T), x.shape); At = (pv, x, jj)
    mask = np.broadcast_to(np.tril(np.ones((T, T), bool)), (n, T, T)); S = tb["s"]
    inv = ex(1.0 / s2)
    # projections of n_h = P h1 / s_h on the frames (tables mixed by a1)
    nh_al, nh_be, nh_pV = h1proj(tb, "al", x, jj, a1) * inv, h1proj(tb, "be", x, jj, a1) * inv, h1proj(tb, "pV", x, jj, a1) * inv
    nh_Fq, nh_Fr = h1proj(tb, "Fq", x, jj, a1) * inv, h1proj(tb, "Fr", x, jj, a1) * inv
    ua = nh_al - tab(tb["nRa"], At)
    ctr = iv.bmm(ua * iv.pt(S["sA"]), nh_be, "nir,njr->nij")
    # ||n_h - n_R|| bound
    off_lo, off_hi = a1.lo.copy(), a1.hi.copy(); ii = np.arange(1, T)
    off_lo[:, ii, ii - 1] = 0; off_hi[:, ii, ii - 1] = 0; off_lo[:, 0, 0] = 0; off_hi[:, 0, 0] = 0; off = I(off_lo, off_hi)
    ps = tab(tb["psi1"], (x, jj)); msum = off.sum(-1)
    lc = iv.bmm(off, ps, "nik,nkr->nir") - ex(msum) * shift(ps)
    nPl = iv.sqrt_nn(iv.sq(lc).sum(-1)) * np.sqrt(S["orth1"]) + msum * (2 * S["s117c"] * SQ)
    nk = tab(tb["nv1"], (x, jj)); nPl = iv.minimum(nPl, (off * ex(nk, 1)).sum(-1) + msum * shift(ex(nk))[..., 0])
    sR = tab(tb["sR"], At); nu = nPl / s2 + tab(tb["nPR"], At) * iv.absv(1.0 / s2 - 1.0 / sR)
    nu = iv.minimum(nu, iv.pt(np.full(nu.shape, 2 * SQ)))
    nnj = iv.sqrt(iv.maximum(iv.sq(s2) - EPS, iv.pt(np.zeros(s2.shape)))) / s2 * SQ
    rho = ex(nu * S["s17c"] + tab(tb["nEt2"], At), -1) * ex(nnj, -2)
    # values
    phi = nh_pV * iv.pt(S["sV"])
    phibar = iv.bmm(am, I(phi.lo.transpose(0, 2, 1), phi.hi.transpose(0, 2, 1)), "nij,nrj->nir")
    dphi = ex(phi, 1) - ex(phibar, 2)
    nvd = iv.sqrt_nn(iv.sq(dphi).sum(-1)) * np.sqrt(S["orthV"]) + 2 * S["sV17c"] * SQ
    vh = nh_Fr + S["cr"]                                                 # V2_j . r_t
    Y = h1proj(tb, "qy", x, jj, a1) + iv.bmm(am, nh_Fq + S["cq"], "nij,njr->nir")   # P y_i . q_r
    gj = (ex(Y, 2) * dphi).sum(-1)
    nPy = iv.sqrt(iv.maximum(iv.sq(sy) - EPS, iv.pt(np.zeros(sy.shape))) * 64.0)
    gerr = nPy * (2 * S["sV17c"] * SQ)
    # attention box
    sc = sm + ctr; sp = sc.mid(); rp = iv.up(rho.hi + np.maximum(sc.hi - sp, sp - sc.lo))
    mx = np.where(mask, sp + rp, -np.inf).max(-1, keepdims=True)
    Alo = iv.exp(I(sp - rp - mx)); Ahi = iv.exp(I(sp + rp - mx))
    Alo = I(np.where(mask, Alo.lo, 0), np.where(mask, Alo.hi, 0)); Ahi = I(np.where(mask, Ahi.lo, 0), np.where(mask, Ahi.hi, 0))
    Slo, Shi = Alo.sum(-1), Ahi.sum(-1)
    hiA = Ahi / (Ahi + ex(Slo) - Alo + I(np.where(mask, 0.0, 1.0)))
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
    Lab = iv.maximum(Lup, Ldn)
    rho2 = Lab * ds / (sy * (sy + sxl) * D) * 2.0 + I(nPD) * I(nPD) / ((sy + sxl) * D)
    wv = ex(vh, 1) - ex(m, 2) * ex(gj / ex(sy * D), -1)
    werr = (iv.absv(m) / ex(sy * D)).hi[:, :, None, :] * gerr.hi[:, :, None, None]
    basew = (ex(am, -1) * wv).sum(-2)
    upv = np.minimum(lp_up(wv.hi, lo_, hi_), vertex_up(sp, rp, wv.hi, mask)); dnv = np.minimum(lp_up(-wv.lo, lo_, hi_), vertex_up(sp, rp, -wv.lo, mask))
    up_ = I(upv) - basew + I((dev[..., None] * werr).sum(-2) * (1 + 1e-12))
    dn_ = I(dnv) + basew + I((dev[..., None] * werr).sum(-2) * (1 + 1e-12))
    G = (iv.maximum(up_, dn_) + iv.absv(m) * ex(rho2)) / ex(sxl)
    E = iv.imax(G, -1)
    return I(np.where(ok, E.lo, np.inf), np.where(ok, E.hi, np.inf))


def ops_pair(i: int, K: int = 8, R: int = 16, RV: int = 8) -> dict[str, int]:
    """Scalar-operation count of E's own work for one (c, i) pair evaluated standalone (no sharing across positions). A length-r dot
    product counts r; interval endpoints are not double counted (an interval op counts as one op, as for a rational evaluator)."""
    t = i + 1                                         # keys j = 0..i
    kf = 2 * R + R + RV                               # key-side frames be, pV, Fq (+ Fr): R + R + R + RV
    h1 = t * (t + 1) // 2 * kf + t * kf               # sum_k<=j a1_jk V(x_k) per key j, plus the H lookup add
    h1 += (t + 1) * 2 * R                             # query-side frames al, qy at position i
    scale = (t * kf + 2 * R)                          # divide by s_h
    ctr = t * R + 2 * R
    leak = t * R * 2 + R * 2 + t * 2 + 12            # lc, its norm, triangle bound, nu
    rho = t * 4
    vals = t * R + t * R + t * R * 3 + t * (R + 2)   # phi scale, phibar, dphi + norm, nvd
    Y = t * R * 2 + R + t * R
    gj = t * R
    box = t * 12 + 10
    tvn = t * 6 + 6
    vertex = (1 + 2 * K) * (t * int(np.ceil(np.log2(max(t, 2)))) + t * 8)     # sort + prefix sums, gj and +-wv per output
    lp = 2 * K * (t * int(np.ceil(np.log2(max(t, 2)))) + t * 6)
    wv = t * K * 4 + K * t * 4
    tail = K * 10 + 20
    parts = dict(h1_proj=h1 + scale, ctr=ctr, leak=leak, rho=rho, values=vals, Y=Y, gj=gj, box=box + tvn, vertex=vertex, lp=lp, wv=wv,
                 tail=tail)
    parts["total"] = sum(parts.values())
    return parts
