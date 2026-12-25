"""A10 L2-B exact-integer twin (explain/L2B_DESIGN.md): sound bounds on s_net(c,i,j) - S_M(c,i,j) for every (query atom, key atom).

Every real is enclosed in a dyadic interval at scale 2^-P (numpy int64, outward rounding, overflow guards). Square roots are integer
square roots rounded outward. The only floats are the final reporting values, which are converted from the integer bounds by exact
division. Vertex sets are exactly those of the design, {0} ∪ {lam (v1(t,k) - v1(a, j-1)) : t, k <= j, k != j-1}, and j = 0 atoms are exact.

Decomposition: s_net - S_M = STR + K + Q + X (design memo). Both numerator sign cases are handled in `ratio_bounds`."""
from __future__ import annotations
import math
from dataclasses import dataclass
from typing import Any
import numpy as np
from fiveax.explain.eps_cell import IV, exact_iv, matvec, layernorm, emul, isqrt_up, ok

P = 20
S = 1 << P
I64 = np.int64
Arr = np.ndarray[Any, Any]
BUCKETS = (0.05, 0.1, 0.2, 0.5, 1.0)


def fl(x: Arr, sh: int) -> Arr:
    return x >> sh


def ce(x: Arr, sh: int) -> Arr:
    return -((-x) >> sh)


def ivdot(X: IV, Y: IV) -> IV:
    """All row-pair dot products X[n] . Y[m] (scale 2^-P), outward rounded, via midpoint-radius."""
    mx = (X.lo + X.hi) >> 1; rx = np.maximum(X.hi - mx, mx - X.lo)
    my = (Y.lo + Y.hi) >> 1; ry = np.maximum(Y.hi - my, my - Y.lo)
    ok(mx, 26); ok(my, 26); ok(rx, 26); ok(ry, 26)
    prod = mx @ my.T
    rad = np.abs(mx) @ ry.T + rx @ np.abs(my).T + rx @ ry.T + mx.shape[1]   # + rounding slack of the midpoints (1 unit each term)
    return IV(fl(prod - rad, P), ce(prod + rad, P))


def iv_scalar_mul(a: IV, b: IV) -> IV:
    p = np.stack([a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi])
    ok(p, 62)
    return IV(fl(p.min(0), P), ce(p.max(0), P))


def div_up(n: Arr, dd: Arr) -> Arr:
    """ceil(n / dd) at scale P for dd > 0 (both at scale P)."""
    return -((-(n << P)) // dd)


def div_dn(n: Arr, dd: Arr) -> Arr:
    return (n << P) // dd


def ratio_bounds(Nlo: Arr, Nhi: Arr, Llo: Arr, Sup: Arr) -> tuple[Arr, Arr]:
    """Bounds on N(x)/s(x) given N in [Nlo, Nhi] over the polytope, 0 < Llo <= s(x) <= Sup (scale P).
    Upper: Nhi >= 0 -> Nhi/Llo (holds where N >= 0 since s >= Llo, and where N < 0 since then N/s < 0); Nhi < 0 -> Nhi/Sup.
    Lower: symmetric (Nlo <= 0 -> Nlo/Llo; Nlo > 0 -> Nlo/Sup)."""
    hi = np.where(Nhi >= 0, div_up(Nhi, Llo), div_up(Nhi, Sup))
    lo = np.where(Nlo <= 0, div_dn(Nlo, Llo), div_dn(Nlo, Sup))
    return lo, hi


@dataclass
class Twin:
    T: int; K: int; imax: int
    atoms: list[tuple[int, int, int]]            # (a, b, j); j = 0 only (t, t, 0)
    lam: Arr                                     # [atom] scale P (upper bound), 0 at j = 0
    STR: IV                                      # [atom, atom]  (query, key)
    Klo: Arr; Khi: Arr; Qlo: Arr; Qhi: Arr; Xlo: Arr; Xhi: Arr      # [query atom, key atom] scale P


def _prefix(W: Any, lam_int30: Arr, T: int) -> dict[str, Any]:
    """Per-atom quantities shared by the as-designed twin and redesign R (exact integers, outward rounded)."""
    K, d = W.E.shape
    E, Pm = exact_iv(W.E), exact_iv(W.P[:T])
    (g1, b1), (g2, b2), _ = [(exact_iv(g), exact_iv(b)) for g, b in W.ln]
    one, zero = IV(np.full(d, S, I64), np.full(d, S, I64)), IV(np.zeros(d, I64), np.zeros(d, I64))
    Wq, Wk = exact_iv(W.Wq[1]), exact_iv(W.Wk[1])
    h0 = IV((E.lo[:, None] + Pm.lo[None]).reshape(-1, d), (E.hi[:, None] + Pm.hi[None]).reshape(-1, d))          # row t*T + k
    u1, _ = layernorm(h0, g1, b1)
    v1 = matvec(matvec(u1, exact_iv(W.Wv[0])), exact_iv(W.Wo[0]))                                                  # [(t,k), d]
    atoms = [(t, t, 0) for t in range(K)] + [(a, b, j) for j in range(1, T) for a in range(K) for b in range(K)]
    na = len(atoms); aa = np.array([x[0] for x in atoms]); bb = np.array([x[1] for x in atoms]); jj = np.array([x[2] for x in atoms])
    base = aa * T + np.maximum(jj - 1, 0)                                                                           # v1 row of the base
    kap = IV(h0.lo[bb * T + jj] + v1.lo[base], h0.hi[bb * T + jj] + v1.hi[base])
    nbar, sbar = layernorm(kap, one, zero)                                                                          # n = Px/s, s lower bound
    # s upper bound of the atom: recompute with hi variance
    def cen(X: IV) -> IV:
        return IV(X.lo - ce(X.hi.sum(-1, keepdims=True), 6), X.hi - fl(X.lo.sum(-1, keepdims=True), 6))
    Pk = cen(kap); Pv = cen(v1)
    lam = np.array([0 if j == 0 else int(lam_int30[a, b, j]) for a, b, j in atoms], dtype=I64)
    lam = -((-lam) >> (30 - P))                                                                                     # scale P, rounded up
    ell = emul(nbar, g2) + b2
    Qv = matvec(ell, Wq); Qv = IV(fl(Qv.lo, 3), ce(Qv.hi, 3))                                                       # l Wq / 8
    Kv = matvec(ell, Wk)                                                                                            # l Wk
    # read-off query qM(b, i) = q_tok[b] + q_pos[i] from the Q2 grid over all (a, b, i) (i = 0 grid uses R1[a,b,0] = h0(b,0)+v1(a,0))
    kap0 = IV(h0.lo[np.repeat(np.arange(K) * T, K)] + v1.lo[np.tile(np.arange(K) * T, K)], h0.hi[np.repeat(np.arange(K) * T, K)] + v1.hi[np.tile(np.arange(K) * T, K)])
    n0, _ = layernorm(kap0, one, zero); Q0 = matvec(emul(n0, g2) + b2, Wq); Q0 = IV(fl(Q0.lo, 3), ce(Q0.hi, 3))   # rows b*K + a
    grid_lo = np.zeros((K, K, T, d), I64); grid_hi = np.zeros((K, K, T, d), I64)
    grid_lo[:, :, 0] = Q0.lo.reshape(K, K, d).transpose(1, 0, 2); grid_hi[:, :, 0] = Q0.hi.reshape(K, K, d).transpose(1, 0, 2)
    sel = jj >= 1; grid_lo[aa[sel], bb[sel], jj[sel]] = Qv.lo[sel]; grid_hi[aa[sel], bb[sel], jj[sel]] = Qv.hi[sel]
    qpos = IV(fl(grid_lo.sum((0, 1)), 6), ce(grid_hi.sum((0, 1)), 6))
    tot_lo, tot_hi = grid_lo.sum((0, 1, 2)), grid_hi.sum((0, 1, 2)); tb_lo, tb_hi = grid_lo.sum((0, 2)), grid_hi.sum((0, 2))
    qtok = IV((tb_lo * K - tot_hi) // (K * K * T), -((-(tb_hi * K - tot_lo)) // (K * K * T)))
    qM = IV(qtok.lo[bb] + qpos.lo[jj], qtok.hi[bb] + qpos.hi[jj])
    STR = ivdot(Qv - qM, Kv)                                                                                       # [query atom, key atom]
    # denominators: L_lo (Cauchy-Schwarz, zeta = Pk/(d sbar)) and s_up (triangle), per atom
    pkn2 = ivdot(Pk, Pk); pkn2 = IV(np.diagonal(pkn2.lo).copy(), np.diagonal(pkn2.hi).copy())                     # ||Pk||^2 (scale P)
    Gvk = ivdot(Pv, Pk)                                                                                            # [(t,k), atom]  <Pv1(t,k), Pk>
    vv = ivdot(Pv, Pv)                                                                                             # [(t,k), (t',k')]
    sbar_hi = isqrt_up(ce(pkn2.hi, 6) * S + (S * S) // 100000 + 1)                                                  # sqrt(||Pk||^2/d + eps) upper, scale P
    def vert_ext_down(Glo: Arr, Ghi: Arr) -> Arr:
        """per atom: max(0, max over vertices (t, k <= j, k != j-1) of Ghi[base, atom] - Glo[(t,k), atom]), i.e. an upper bound on
        -(min_v <P d_v, Pk>) with outward rounding."""
        out = np.zeros(na, I64); G3 = Glo.reshape(K, T, -1)
        for n_ in range(na):
            j = jj[n_]
            if j == 0:
                continue
            ks = [k for k in range(j + 1) if k != j - 1]
            out[n_] = max(0, int((Ghi[base[n_], n_] - G3[:, ks, n_]).max()))
        return out
    dmin = vert_ext_down(Gvk.lo, Gvk.hi)
    Lnum = pkn2.lo - ce(lam * dmin, P)                                                                             # >= <P(k+r), Pk> on the polytope
    Llo = np.where(Lnum > 0, (Lnum * S) // (64 * sbar_hi), 0)
    # s_up: (||Pk|| + lam * max_v ||Pd||)  ; ||Pd||^2 = vv[v,v] - 2 vv[v,b] + vv[b,b]
    dv = np.diagonal(vv.hi)
    maxd = np.zeros(na, I64)
    for n_ in range(na):
        j = jj[n_]
        if j == 0:
            continue
        ks = np.array([t * T + k for t in range(K) for k in range(j + 1) if k != j - 1]); b_ = base[n_]
        nd2 = dv[ks] - 2 * vv.lo[ks, b_] + dv[b_]; maxd[n_] = int(isqrt_up(np.array([max(int(nd2.max()), 0) * S]))[0])
    pkn = isqrt_up(pkn2.hi * S)
    rad = pkn + ce(lam * maxd, P)
    Sup = isqrt_up(ce(rad * rad, 6) + (S * S) // 100000 + 1)
    inv_s = IV(div_dn(np.full(na, S, I64), sbar_hi), div_up(np.full(na, S, I64), np.maximum(sbar, 1)))            # 1/sbar
    return dict(locals())


def build(W: Any, lam_int30: Arr, T: int, imax: int) -> Twin:
    pf = _prefix(W, lam_int30, T)
    K, d, na, atoms, jj, base = pf["K"], pf["d"], pf["na"], pf["atoms"], pf["jj"], pf["base"]
    lam, STR, Llo, Sup, inv_s, Pk, Pv, Qv, Kv, g2, Wq, Wk = (pf[k] for k in ("lam", "STR", "Llo", "Sup", "inv_s", "Pk", "Pv", "Qv", "Kv", "g2", "Wq", "Wk"))
    # per-pair terms for clean queries i <= imax (row = query atom, col = key atom with j <= i)
    qsel = np.nonzero((jj >= 1) & (jj <= imax))[0]
    # K term: w_K(qa) = g2 * (Qv Wk^T) ; N(x) = <w_K, P x>
    wK = emul(matvec(Qv, IV(Wk.lo.T.copy(), Wk.hi.T.copy())), g2)
    _kq = matvec(Kv, IV(Wq.lo.T.copy(), Wq.hi.T.copy())); wQ = emul(IV(fl(_kq.lo, 3), ce(_kq.hi, 3)), g2)
    Klo = np.zeros((na, na), I64); Khi = np.zeros((na, na), I64); Qlo = np.zeros((na, na), I64); Qhi = np.zeros((na, na), I64)
    Xlo = np.zeros((na, na), I64); Xhi = np.zeros((na, na), I64)
    N0K = ivdot(wK, Pk)                                    # [qa, ka]
    TK = ivdot(wK, Pv)                                     # [qa, (t,k)]
    _n0q = ivdot(wQ, Pk); N0Q = (_n0q.lo.T.copy(), _n0q.hi.T.copy()); del _n0q   # [qa, ka] = <wQ(ka), Pk(qa)>
    TQ = ivdot(wQ, Pv)                                     # [ka, (t,k)]
    # cross-term Gram tables with A~ = diag(g) Wq Wk^T diag(g) / 8 :  Pv A~ Pv^T, Pv A~ Pk^T, Pk A~ Pv^T, Pk A~ Pk^T
    gq = emul(Pv, g2); gk = emul(Pk, g2)
    Aq_v = matvec(gq, Wq); Ak_v = matvec(gq, Wk); Aq_k = matvec(gk, Wq); Ak_k = matvec(gk, Wk)
    def sh3(X: IV) -> IV:
        return IV(fl(X.lo, 3), ce(X.hi, 3))
    Gvv = ivdot(sh3(Aq_v), Ak_v)                           # [(t,k)_q, (t',k')_k]
    Gvk2 = ivdot(sh3(Aq_v), Ak_k)                          # [(t,k)_q, ka]
    Gkv = ivdot(sh3(Aq_k), Ak_v)                           # [qa, (t',k')_k]
    Gkk = ivdot(sh3(Aq_k), Ak_k)                           # [qa, ka]
    ci = IV(div_dn(np.full(na, S, I64), Sup) - inv_s.hi, div_up(np.full(na, S, I64), np.maximum(Llo, 1)) - inv_s.lo)   # c = 1/s - 1/sbar
    rs = IV(div_dn(np.full(na, S, I64), Sup), div_up(np.full(na, S, I64), np.maximum(Llo, 1)))                         # 1/s(x)
    TKr, TQr = TK.lo.reshape(na, K, T), TQ.lo.reshape(na, K, T)
    TKh, TQh = TK.hi.reshape(na, K, T), TQ.hi.reshape(na, K, T)
    G4l, G4h = Gvv.lo.reshape(K, T, K, T), Gvv.hi.reshape(K, T, K, T)
    for qa in qsel:
        a, b, i = atoms[qa]
        ka = np.nonzero(jj <= i)[0]; jk = jj[ka]; bk = base[ka]
        if Llo[qa] <= 0:
            Klo[qa, ka] = Khi[qa, ka] = 0; Klo[qa, ka] = -(1 << 40); Khi[qa, ka] = 1 << 40
            Qlo[qa, ka] = -(1 << 40); Qhi[qa, ka] = 1 << 40; Xlo[qa, ka] = -(1 << 40); Xhi[qa, ka] = 1 << 40
            continue
        qks = [k for k in range(i + 1) if k != i - 1]
        # ---- K term (key leak), per key atom: vertex set of ka
        colmax_h = TKh[qa].max(0); colmin_l = TKr[qa].min(0)                                        # over t, per position k
        pmax = np.maximum.accumulate(colmax_h); pmin = np.minimum.accumulate(colmin_l)
        vmax = np.where(jk >= 2, np.maximum(pmax[np.maximum(jk - 2, 0)], colmax_h[jk]), colmax_h[jk])
        vmin = np.where(jk >= 2, np.minimum(pmin[np.maximum(jk - 2, 0)], colmin_l[jk]), colmin_l[jk])
        dKh = np.maximum(0, vmax - TK.lo[qa, bk]); dKl = np.minimum(0, vmin - TK.hi[qa, bk])
        dKh = np.where(jk == 0, 0, dKh); dKl = np.where(jk == 0, 0, dKl)
        Nh = N0K.hi[qa, ka] + ce(lam[ka] * dKh, P); Nl = N0K.lo[qa, ka] + fl(lam[ka] * dKl, P)
        Lk = Llo[ka]; bad = Lk <= 0
        lo_, hi_ = ratio_bounds(Nl, Nh, np.maximum(Lk, 1), Sup[ka])
        f0 = iv_scalar_mul(IV(N0K.lo[qa, ka], N0K.hi[qa, ka]), IV(inv_s.lo[ka], inv_s.hi[ka]))
        Klo[qa, ka] = np.where(bad, -(1 << 40), lo_ - f0.hi); Khi[qa, ka] = np.where(bad, 1 << 40, hi_ - f0.lo)
        # ---- Q term (query leak), per key atom functional on the query's vertex set
        cmh = TQh[ka][:, :, qks].reshape(len(ka), -1).max(1); cml = TQr[ka][:, :, qks].reshape(len(ka), -1).min(1)
        dQh = np.maximum(0, cmh - TQ.lo[ka, base[qa]]); dQl = np.minimum(0, cml - TQ.hi[ka, base[qa]])
        Nh = N0Q[1][qa, ka] + ce(lam[qa] * dQh, P); Nl = N0Q[0][qa, ka] + fl(lam[qa] * dQl, P)
        lo_, hi_ = ratio_bounds(Nl, Nh, np.full(len(ka), Llo[qa]), np.full(len(ka), Sup[qa]))
        f0 = iv_scalar_mul(IV(N0Q[0][qa, ka], N0Q[1][qa, ka]), IV(np.full(len(ka), inv_s.lo[qa]), np.full(len(ka), inv_s.hi[qa])))
        Qlo[qa, ka] = lo_ - f0.hi; Qhi[qa, ka] = hi_ - f0.lo
        # ---- X term: T1 + T2 + T3 + T4
        # T1 numerator: lam_i lam_j * max/min over vertex pairs of (G(v,v') - G(v,bj) - G(bi,v') + G(bi,bj)), decoupled, incl. 0
        bi = base[qa]; Gq = G4h[:, qks]                                                   # [t, k in qks, t', k']
        A1h = Gq.max((0, 1)).max(0); A1l = G4l[:, qks].min((0, 1)).min(0)                 # per key position k': max over t,k,t'
        p1h = np.maximum.accumulate(A1h); p1l = np.minimum.accumulate(A1l)
        m1h = np.where(jk >= 2, np.maximum(p1h[np.maximum(jk - 2, 0)], A1h[jk]), A1h[jk])
        m1l = np.where(jk >= 2, np.minimum(p1l[np.maximum(jk - 2, 0)], A1l[jk]), A1l[jk])
        # -G(v, bj) over v in query vertex set
        Gvb_h = Gvv.hi[:, bk].reshape(K, T, -1)[:, qks].reshape(-1, len(ka)); Gvb_l = Gvv.lo[:, bk].reshape(K, T, -1)[:, qks].reshape(-1, len(ka))
        m2h = -Gvb_l.min(0); m2l = -Gvb_h.max(0)
        # -G(bi, v') over v' in key vertex set
        rowh = G4h[a, max(i - 1, 0)].copy(); rowl = G4l[a, max(i - 1, 0)].copy()      # [t', k']
        rcmax = (-rowl).max(0); rcmin = (-rowh).min(0)
        pr1 = np.maximum.accumulate(rcmax); pr2 = np.minimum.accumulate(rcmin)
        m3h = np.where(jk >= 2, np.maximum(pr1[np.maximum(jk - 2, 0)], rcmax[jk]), rcmax[jk])
        m3l = np.where(jk >= 2, np.minimum(pr2[np.maximum(jk - 2, 0)], rcmin[jk]), rcmin[jk])
        gbb_h = Gvv.hi[bi, bk]; gbb_l = Gvv.lo[bi, bk]
        Th = np.maximum(0, m1h + m2h + m3h + gbb_h); Tl = np.minimum(0, m1l + m2l + m3l + gbb_l)
        Th = np.where(jk == 0, 0, Th); Tl = np.where(jk == 0, 0, Tl)
        ll = ce(lam[qa] * lam[ka], P)
        T1n = IV(fl(Tl * ll, P), ce(Th * ll, P))
        rr = iv_scalar_mul(IV(np.full(len(ka), rs.lo[qa]), np.full(len(ka), rs.hi[qa])), IV(rs.lo[ka], rs.hi[ka]))
        T1 = iv_scalar_mul(T1n, rr)
        # T2 = c_j * lam_i * (max over query vertices of G(v, ka) - G(bi, ka)) * (1/s_i)
        Gq2h = Gvk2.hi[:, ka].reshape(K, T, -1)[:, qks].reshape(-1, len(ka)).max(0); Gq2l = Gvk2.lo[:, ka].reshape(K, T, -1)[:, qks].reshape(-1, len(ka)).min(0)
        t2h = np.maximum(0, Gq2h - Gvk2.lo[bi, ka]); t2l = np.minimum(0, Gq2l - Gvk2.hi[bi, ka])
        t2 = IV(fl(lam[qa] * t2l, P), ce(lam[qa] * t2h, P))
        T2 = iv_scalar_mul(iv_scalar_mul(t2, IV(np.full(len(ka), rs.lo[qa]), np.full(len(ka), rs.hi[qa]))), IV(ci.lo[ka], ci.hi[ka]))
        # T3 = c_i * lam_j * (max over key vertices of G(qa, v') - G(qa, bj)) * (1/s_j)
        g3h = Gkv.hi[qa].reshape(K, T).max(0); g3l = Gkv.lo[qa].reshape(K, T).min(0)
        q3h = np.maximum.accumulate(g3h); q3l = np.minimum.accumulate(g3l)
        v3h = np.where(jk >= 2, np.maximum(q3h[np.maximum(jk - 2, 0)], g3h[jk]), g3h[jk]); v3l = np.where(jk >= 2, np.minimum(q3l[np.maximum(jk - 2, 0)], g3l[jk]), g3l[jk])
        t3h = np.where(jk == 0, 0, np.maximum(0, v3h - Gkv.lo[qa, bk])); t3l = np.where(jk == 0, 0, np.minimum(0, v3l - Gkv.hi[qa, bk]))
        t3 = IV(fl(lam[ka] * t3l, P), ce(lam[ka] * t3h, P))
        T3 = iv_scalar_mul(iv_scalar_mul(t3, IV(rs.lo[ka], rs.hi[ka])), IV(np.full(len(ka), ci.lo[qa]), np.full(len(ka), ci.hi[qa])))
        T4 = iv_scalar_mul(iv_scalar_mul(IV(np.full(len(ka), ci.lo[qa]), np.full(len(ka), ci.hi[qa])), IV(ci.lo[ka], ci.hi[ka])), IV(Gkk.lo[qa, ka], Gkk.hi[qa, ka]))
        Xlo[qa, ka] = T1.lo + T2.lo + T3.lo + T4.lo; Xhi[qa, ka] = T1.hi + T2.hi + T3.hi + T4.hi
    return Twin(T=T, K=K, imax=imax, atoms=atoms, lam=lam, STR=STR, Klo=Klo, Khi=Khi, Qlo=Qlo, Qhi=Qhi, Xlo=Xlo, Xhi=Xhi)


def _vmax_prefix(col: Arr, jk: Arr, fn: Any) -> Arr:
    """per key position j: reduce col[k] over k <= j, k != j-1 (prefix reduction; col indexed by position)."""
    acc = fn.accumulate(col)
    return np.where(jk >= 2, fn(acc[np.maximum(jk - 2, 0)], col[jk]), col[jk])


def _norm_up(X: IV) -> Arr:
    """per row: upper bound on the Euclidean norm (scale P)."""
    m = np.maximum(np.abs(X.lo), np.abs(X.hi)); ok(m, 30)
    return np.asarray(isqrt_up((m * m).sum(-1)), dtype=I64)


def _hull(X: IV, rows: Arr) -> IV:
    return IV(X.lo[rows].min(0), X.hi[rows].max(0))


def build_r(W: Any, lam_int30: Arr, T: int, imax: int) -> Twin:
    """Redesign R of L2B_DESIGN.md (R1 ball cross term, R2 query token only with hull over x_{i-1}, R3 Cauchy-Schwarz vertex terms).
    s_net - S_M = A + Q + X with A = <wK, n(x_j)> + Qv.(beta Wk) - qM.Kv (exact identity, = STR + K), |Q| <= ||wQ(k)|| rho_i,
    |X| <= rho_i ||A~|| rho_j. Bounds are computed per (b, i) and copied to the query atoms (a, b, i)."""
    pf = _prefix(W, lam_int30, T)
    K, d, na, atoms, jj, aa, bb, base = (pf[k] for k in ("K", "d", "na", "atoms", "jj", "aa", "bb", "base"))
    lam, Sup, inv_s, Pk, Pv, Qv, Kv, qM, g2, b2, Wq, Wk, vv, pkn2, sbar_hi, maxd = (pf[k] for k in (
        "lam", "Sup", "inv_s", "Pk", "Pv", "Qv", "Kv", "qM", "g2", "b2", "Wq", "Wk", "vv", "pkn2", "sbar_hi", "maxd"))
    BIG = 1 << 40
    pkn = isqrt_up(pkn2.hi * S)                                                                   # ||P kappa|| upper
    # R3: L_lo numerator  <P(k+r), Pk> >= ||Pk||^2 - lam * max_v ||P d_v|| * ||Pk||
    Lnum = pkn2.lo - ce(ce(lam * maxd, P) * pkn, P)
    Llo = np.where(Lnum > 0, (Lnum * S) // (64 * sbar_hi), 0)
    good = Llo > 0
    rs_hi = np.where(good, div_up(np.full(na, S, I64), np.maximum(Llo, 1)), BIG)                 # 1/s(x) upper
    c_lo = div_dn(np.full(na, S, I64), Sup) - inv_s.hi
    c_hi = rs_hi - inv_s.lo
    cmax = np.maximum(np.abs(c_lo), np.abs(c_hi))
    # rho >= ||Delta n|| = ||P r / s + P kappa c||  (R1)
    rho = np.where(good, ce(ce(lam * maxd, P) * rs_hi, P) + ce(pkn * cmax, P), BIG)
    # ||A~|| with A~ = diag(g) Wq Wk^T diag(g) / 8: min(Frobenius, sqrt(||.||_1 ||.||_inf)) on an interval enclosure
    gWq = emul(IV(Wq.lo.T.copy(), Wq.hi.T.copy()), g2); gWk = emul(IV(Wk.lo.T.copy(), Wk.hi.T.copy()), g2)   # rows = head dim e
    At = ivdot(IV(gWq.lo.T.copy(), gWq.hi.T.copy()), IV(gWk.lo.T.copy(), gWk.hi.T.copy()))                 # [d, d] scale P (x8)
    Am = -((-np.maximum(np.abs(At.lo), np.abs(At.hi))) >> 3)                                                  # |A~| entrywise upper
    fro = math.isqrt(sum(int(x) * int(x) for x in Am.ravel())) + 1
    n1 = int(Am.sum(0).max()); ninf = int(Am.sum(1).max())
    hold = math.isqrt(n1 * ninf) + 1
    Anorm = min(fro, hold)
    # per key atom: ||wQ(k)||, wQ = g (Kv Wq^T) / 8
    _kq = matvec(Kv, IV(Wq.lo.T.copy(), Wq.hi.T.copy())); wQ = emul(IV(fl(_kq.lo, 3), ce(_kq.hi, 3)), g2)
    wQn = _norm_up(wQ)
    # per query atom: wK = g (Qv Wk^T), Qv.(beta Wk)
    wK = emul(matvec(Qv, IV(Wk.lo.T.copy(), Wk.hi.T.copy())), g2)
    bWk = matvec(IV(b2.lo[None].copy(), b2.hi[None].copy()), Wk)                                 # [1, d]
    QB = ivdot(Qv, bWk); QB = IV(QB.lo[:, 0].copy(), QB.hi[:, 0].copy())
    qMK = ivdot(qM, Kv)                                                                          # [query atom, key atom]; qM indep. of a
    Klo = np.zeros((na, na), I64); Khi = np.zeros((na, na), I64)
    Qlo = np.zeros((na, na), I64); Qhi = np.zeros((na, na), I64); Xlo = np.zeros((na, na), I64); Xhi = np.zeros((na, na), I64)
    for i in range(1, imax + 1):
        for b in range(K):
            qas = np.nonzero((jj == i) & (bb == b))[0]
            ka = np.nonzero(jj <= i)[0]; jk = jj[ka]; bk = base[ka]
            if not good[qas].all():
                Klo[qas[:, None], ka] = -BIG; Khi[qas[:, None], ka] = BIG; continue
            wKh = _hull(wK, qas)
            N0 = ivdot(IV(wKh.lo[None].copy(), wKh.hi[None].copy()), IV(Pk.lo[ka], Pk.hi[ka]))
            N0l, N0h = N0.lo[0], N0.hi[0]
            TK = ivdot(IV(wKh.lo[None].copy(), wKh.hi[None].copy()), Pv)                        # [1, (t,k)]
            TKl, TKh = TK.lo[0].reshape(K, T), TK.hi[0].reshape(K, T)
            colmax = TKh.max(0); colmin = TKl.min(0)
            vmax = _vmax_prefix(colmax, jk, np.maximum); vmin = _vmax_prefix(colmin, jk, np.minimum)
            dKh = np.where(jk == 0, 0, np.maximum(0, vmax - TK.lo[0, bk])); dKl = np.where(jk == 0, 0, np.minimum(0, vmin - TK.hi[0, bk]))
            Nh = N0h + ce(lam[ka] * dKh, P); Nl = N0l + fl(lam[ka] * dKl, P)
            lo_, hi_ = ratio_bounds(Nl, Nh, np.maximum(Llo[ka], 1), Sup[ka])
            bad = ~good[ka]
            qb = _hull(IV(QB.lo, QB.hi), qas); qmk_l = qMK.lo[qas[0], ka]; qmk_h = qMK.hi[qas[0], ka]
            Alo = np.where(bad, -BIG, lo_ + qb.lo - qmk_h); Ahi = np.where(bad, BIG, hi_ + qb.hi - qmk_l)
            rq = int(rho[qas].max()); CAP = 1 << 30                  # rho >= 2^30 (i.e. >= 1024) treated as vacuous: no int64 overflow
            vk = bad | (rho[ka] >= CAP); rk = np.minimum(rho[ka], CAP)
            Qb = np.full(len(ka), BIG, I64) if rq >= CAP else ce(wQn[ka] * rq, P)
            Xb = np.full(len(ka), BIG, I64) if rq >= CAP else np.where(vk, BIG, ce(ce(rq * rk, P) * Anorm, P))
            Klo[qas[:, None], ka] = Alo; Khi[qas[:, None], ka] = Ahi
            Qlo[qas[:, None], ka] = -Qb; Qhi[qas[:, None], ka] = Qb
            Xlo[qas[:, None], ka] = -Xb; Xhi[qas[:, None], ka] = Xb
    zero = IV(np.zeros((na, na), I64), np.zeros((na, na), I64))
    return Twin(T=T, K=K, imax=imax, atoms=atoms, lam=lam, STR=zero, Klo=Klo, Khi=Khi, Qlo=Qlo, Qhi=Qhi, Xlo=Xlo, Xhi=Xhi)


def pair_bounds(tw: Twin) -> tuple[Arr, Arr]:
    """[lo, hi] (scale P) of s_net - S_M for each (query atom, key atom)."""
    return tw.STR.lo + tw.Klo + tw.Qlo + tw.Xlo, tw.STR.hi + tw.Khi + tw.Qhi + tw.Xhi


def atom_index(tw: Twin) -> dict[tuple[int, int, int], int]:
    return {a: n for n, a in enumerate(tw.atoms)}


def bucket(lam_scaled: Arr) -> Arr:
    out: Arr = np.searchsorted(np.array([round(b * S) for b in BUCKETS]), lam_scaled); return np.minimum(out, len(BUCKETS) - 1)


def cell_table(tw: Twin) -> Arr:
    """Delta-hat[i, j, B(lam_i), B(lam_j), matched] (scale P), max over atom pairs; -1 where no pair."""
    lo, hi = pair_bounds(tw); D = np.maximum(-lo, hi)
    jj = np.array([x[2] for x in tw.atoms]); aa = np.array([x[0] for x in tw.atoms]); bb = np.array([x[1] for x in tw.atoms])
    bl = bucket(tw.lam); out = np.full((tw.imax + 1, tw.imax + 1, len(BUCKETS), len(BUCKETS), 2), -1, I64)
    for qa in np.nonzero((jj >= 1) & (jj <= tw.imax))[0]:
        i = jj[qa]; ka = np.nonzero(jj <= i)[0]; mt = ((aa[ka] == bb[qa]) & (jj[ka] >= 1)).astype(int)
        np.maximum.at(out, (np.full(len(ka), i), jj[ka], np.full(len(ka), bl[qa]), bl[ka], mt), D[qa, ka])
    return out


__all__ = ["build", "build_r", "pair_bounds", "cell_table", "atom_index", "Twin", "math"]
