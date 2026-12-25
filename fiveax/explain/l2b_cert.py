"""A10 L2-B certificate: exact-integer mirror of the Lean kernel checker (explain/L2B_DESIGN.md, addendum K).

Every vector is a *box* at scale 2^-P: integer centre c (length d) and one integer radius r >= 0, meaning |x_e - c_e/2^P| <= r/2^P for
every coordinate e. Scalars are intervals [lo, hi] at scale 2^-P (lean `X.Iv`). All operations round outward and are integer-exact,
so the Lean checker recomputes exactly these integers (Kronecker-packed dots in Lean; here exact dots by a 2^15 split, since
|c| < 2^30 products overflow int64). The statement's table is at scale 2^-20: Delta-hat = ceil(D / 2^(P-20)).

Mathematics (design memo): s_net - S_M = STR + K + Q + X, with h1(c, j) = R1(c_{j-1}, c_j, j) + r_j, r_j in lam_j conv{0, d_v},
d_v = v1(t, k) - v1(c_{j-1}, j-1) over V(j) = {(t, k): k <= j, k != j-1}. Both numerator signs are handled in `ratio`; the LN2 denominator
lower bound is the Cauchy-Schwarz form <Px, Pkappa>/(d * sbar_hi); the cross term is the exact Delta-n expansion X = T1 + T2 + T3 + T4."""
from __future__ import annotations
from dataclasses import dataclass, field
from fractions import Fraction
from math import isqrt
from typing import Any
import numpy as np

P = 26
S = 1 << P
D = 64
I64 = np.int64
Arr = np.ndarray[Any, Any]
CMAX = 1 << 30                      # |centre| < CMAX for every packed vector (checked): |x| < 16
THR = [52429, 104858, 209715, 524288, 1048576]


def fl(x: Any, s: int) -> Any:
    return x >> s


def ce(x: Any, s: int) -> Any:
    return -((-x) >> s)


@dataclass
class Box:
    c: Arr          # [..., d] int64
    r: Arr          # [...]    int64


def l1(c: Arr) -> Arr:
    out: Arr = np.abs(c).sum(-1); return out


def xdot(A: Arr, B: Arr) -> Arr:
    """Exact A @ B.T for |entries| < 2^30 (object result): split x = h 2^15 + l, 0 <= l < 2^15, every partial product fits int64."""
    Ah, Al = A >> 15, A & 0x7FFF; Bh, Bl = B >> 15, B & 0x7FFF
    hh = (Ah @ Bh.T).astype(object); mid = (Ah @ Bl.T + Al @ Bh.T).astype(object); ll_ = (Al @ Bl.T).astype(object)
    out: Arr = hh * (1 << 30) + mid * (1 << 15) + ll_
    return out


def bdot(X: Box, Y: Box) -> tuple[Arr, Arr]:
    """All row pairs: interval (scale P) of sum_e x_e y_e. |x.y - Dc/2^2P| <= (rx |cy|_1 + ry |cx|_1 + d rx ry)/2^2P."""
    Dc = xdot(X.c, Y.c)
    R = (X.r[:, None] * l1(Y.c)[None, :] + l1(X.c)[:, None] * Y.r[None, :] + D * X.r[:, None] * Y.r[None, :]).astype(object)
    return ((Dc - R) >> P).astype(I64), (-((-(Dc + R)) >> P)).astype(I64)


def iv_box(lo: Arr, hi: Arr) -> Box:
    """Per-coordinate intervals (last axis) -> one box: centre floor((lo+hi)/2), radius max distance."""
    c = (lo + hi) >> 1
    return Box(c, np.maximum(hi - c, c - lo).max(-1))


def matvec(X: Box, cols: Box) -> Box:
    """y_f = sum_e x_e M[e, f] with M given by its column boxes cols.c[f] (length d), cols.r[f]."""
    lo, hi = bdot(X, cols)
    return iv_box(lo, hi)


def cent(X: Box) -> Box:
    return Box(X.c - (X.c.sum(-1, keepdims=True) >> 6), 2 * X.r + 1)


def add(X: Box, Y: Box) -> Box:
    return Box(X.c + Y.c, X.r + Y.r)


def sub(X: Box, Y: Box) -> Box:
    return Box(X.c - Y.c, X.r + Y.r)


def emul(X: Box, Y: Box) -> Box:
    """Elementwise product (broadcast): centre floor(cx cy / 2^P); radius max_e ceil((|cx| ry + rx |cy| + rx ry)/2^P) + 1."""
    cx, cy = np.broadcast_arrays(X.c, Y.c); rx = np.broadcast_to(np.asarray(X.r)[..., None], cx.shape); ry = np.broadcast_to(np.asarray(Y.r)[..., None], cy.shape)
    co, yo = cx.astype(object), cy.astype(object)
    c = ((co * yo) >> P).astype(I64)
    r = (-((-(np.abs(co) * ry.astype(object) + rx.astype(object) * np.abs(yo) + rx.astype(object) * ry.astype(object))) >> P)).max(-1).astype(I64) + 1
    return Box(c, np.asarray(r, dtype=I64))


def scal_box(lo: Arr, hi: Arr) -> Box:
    """A scalar interval as a constant box over d coordinates (broadcast centre)."""
    c = (lo + hi) >> 1
    return Box(np.repeat(c[..., None], D, -1), np.maximum(hi - c, c - lo))


def recip(lo: Arr, hi: Arr) -> tuple[Arr, Arr]:
    """[1/hi, 1/lo] at scale P for 0 < lo <= hi (scale P)."""
    return (S * S) // hi, -((-(S * S)) // lo)


def ivmul(a: tuple[Arr, Arr], b: tuple[Arr, Arr]) -> tuple[Arr, Arr]:
    """lean X.Iv.mul P."""
    A0, A1, B0, B1 = (np.asarray(x).astype(object) for x in (a[0], a[1], b[0], b[1]))
    p = np.stack(np.broadcast_arrays(A0 * B0, A0 * B1, A1 * B0, A1 * B1))
    return (p.min(0) >> P).astype(I64), (-((-p.max(0)) >> P)).astype(I64)


def ratio(Nl: Arr, Nh: Arr, L: Arr, U: Arr) -> tuple[Arr, Arr]:
    """Bounds on N/s for N in [Nl, Nh], 0 < L <= s <= U (all scale P): hi = Nh/L if Nh >= 0 else Nh/U; lo = Nl/L if Nl <= 0 else Nl/U."""
    Nh_, Nl_, L_, U_ = (np.asarray(x).astype(object) for x in (Nh, Nl, L, U))
    hi = np.where(Nh >= 0, -((-(Nh_ * S)) // L_), -((-(Nh_ * S)) // U_))
    lo = np.where(Nl <= 0, (Nl_ * S) // L_, (Nl_ * S) // U_)
    return lo.astype(I64), hi.astype(I64)


def wbox(Wt: Arr) -> Box:
    """Exact float32 matrix rows as boxes: centre floor(w 2^P), radius 1. Rows of the given array become boxes."""
    c = np.array([[int(Fraction(float(np.float32(x))) * S // 1) for x in row] for row in Wt], dtype=I64)
    return Box(c, np.ones(len(c), I64))


def vbox(v: Arr) -> Box:
    c = np.array([int(Fraction(float(np.float32(x))) * S // 1) for x in v], dtype=I64)
    return Box(c, np.array(1, I64))


def lamP(l30: int) -> int:
    """statement scale 2^-20 (buckets)."""
    return -((-l30) >> 10)


def lamI(l30: int) -> int:
    """internal scale 2^-P, rounded up."""
    return -((-l30) >> (30 - P))


def bkt(lp: int) -> int:
    return min(4, sum(1 for t in THR if t < lp))


@dataclass
class Cert:
    T: int; K: int; imax: int
    atoms: list[tuple[int, int, int]]                 # grid atoms (a, b, j), index n = (j*K + a)*K + b
    lam: Arr                                          # [n] scale P (0 at j = 0)
    vb: Arr                                           # [n] vertex index of the base v1(a, prv j): a*T + prv j
    box: dict[str, Box] = field(default_factory=dict)
    sc: dict[str, Arr] = field(default_factory=dict)  # per-atom scalars
    vx: dict[str, Box] = field(default_factory=dict)  # per-vertex boxes, vertex index t*T + k
    wt: dict[str, Any] = field(default_factory=dict)  # weight boxes, read-off query boxes, exact weight ints and scales


def aidx(K: int, a: int, b: int, j: int) -> int:
    return (j * K + a) * K + b


def build(W: Any, ul24: dict[tuple[int, int], list[tuple[int, int]]], lam30: Arr, T: int, imax: int) -> Cert:
    """Per-vertex and per-atom boxes and scalars (the per-atom hints of the Lean data). `ul24` is A8's LN1 output (`D0.ul`, scale 2^-24)."""
    K = W.E.shape[0]
    # weights as boxes (rows of the stored array; columns of M are rows of M^T)
    OV = np.array([[Fraction(0)] * D for _ in range(D)], dtype=object)
    Wv = [[Fraction(float(np.float32(x))) for x in row] for row in W.Wv[0]]; Wo = [[Fraction(float(np.float32(x))) for x in row] for row in W.Wo[0]]
    for e in range(D):
        for f in range(D):
            OV[e, f] = sum(Wv[e][h] * Wo[h][f] for h in range(D))
    OVc = Box(np.array([[int(OV[e, f] * S // 1) for e in range(D)] for f in range(D)], dtype=I64), np.ones(D, I64))   # columns
    q8 = np.asarray(W.Wq[1], dtype=np.float64) / 8.0                     # exact: /8 is a power of two
    Qc = wbox(q8.T); Kc = wbox(np.asarray(W.Wk[1]).T); Qr = wbox(q8); Kr = wbox(np.asarray(W.Wk[1]))  # columns of Wq/8, Wk; rows
    g2, b2 = vbox(W.ln[1][0]), vbox(W.ln[1][1])
    # vertices: u (A8 intervals at 2^-24) -> box at 2^-20 ; v1 = u OV ; Pv1 ; gamma Pv1 ; AQv, AKv
    nv = K * T
    lo24 = np.array([[ul24[t, k][e][0] for e in range(D)] for t in range(K) for k in range(T)], dtype=I64)
    hi24 = np.array([[ul24[t, k][e][1] for e in range(D)] for t in range(K) for k in range(T)], dtype=I64)
    uc = (lo24 + hi24) << (P - 25)                                        # midpoint at scale 2^-P (P >= 25: exact)
    ur = np.maximum((hi24 << (P - 24)) - uc, uc - (lo24 << (P - 24))).max(-1)
    U = Box(uc, ur)
    v1 = matvec(U, OVc); Pv = cent(v1); gPv = emul(Pv, g2)
    vx = dict(u=U, v1=v1, Pv=Pv, AQv=matvec(gPv, Qc), AKv=matvec(gPv, Kc))
    # grid atoms
    atoms = [(a, b, j) for j in range(T) for a in range(K) for b in range(K)]
    na = len(atoms); aa = np.array([x[0] for x in atoms]); bb = np.array([x[1] for x in atoms]); jj = np.array([x[2] for x in atoms])
    pj = np.maximum(jj - 1, 0); vb = aa * T + pj
    sx = max(Fraction(float(np.float32(x))).denominator.bit_length() - 1 for x in np.concatenate([W.E.ravel(), W.P[:T].ravel()]))
    e0c = np.array([[int((Fraction(float(np.float32(W.E[b, e]))) + Fraction(float(np.float32(W.P[j, e])))) * S // 1) for e in range(D)]
                    for (a, b, j) in atoms], dtype=I64)
    kap = add(Box(e0c, np.ones(na, I64)), Box(v1.c[vb], v1.r[vb]))
    Pk = cent(kap)
    n2lo, n2hi = bdot(Pk, Pk); n2lo, n2hi = np.diagonal(n2lo).copy(), np.diagonal(n2hi).copy()
    # sbar = sqrt(n2/64 + 1e-5): slo, shi with 6400000 slo^2 <= 100000 n2lo 2^P + 64 2^2P <= 6400000 shi^2
    def sq_lo(n: int) -> int:
        v = 100000 * n * S + 64 * S * S
        return isqrt(max(v, 0) // 6400000)
    def sq_hi(n: int) -> int:
        v = 100000 * n * S + 64 * S * S; s = isqrt(v // 6400000)
        while 6400000 * s * s < v:
            s += 1
        return s
    slo = np.array([sq_lo(int(n)) for n in n2lo], dtype=I64); shi = np.array([sq_hi(int(n)) for n in n2hi], dtype=I64)
    assert (slo > 0).all()
    ilo, ihi = recip(slo, shi)
    nbar = emul(Pk, scal_box(ilo, ihi))
    ell = add(emul(nbar, g2), b2)
    Qv = matvec(ell, Qc); Kv = matvec(ell, Kc)
    gPk = emul(Pk, g2); AQ = matvec(gPk, Qc); AK = matvec(gPk, Kc)
    wK = emul(matvec(Qv, Kr), g2); wQ = emul(matvec(Kv, Qr), g2)
    # read-off query qM = qtok + qpos (grid averages of Qv; Q2 = Qv on the grid)
    Qg = Qv.c.reshape(T, K, K, D); Rg = Qv.r.reshape(T, K, K)
    # qpos[i] = (sum_{a,b} Q2)/K^2 ; qtok[b] = (K sum_{a,i} Q2[.,b,.] - sum_all Q2)/(K K T); x/N in box(floor(c/N), ceil(r/N) + 1)
    NP, NT = K * K, K * K * T
    pos_c = Qg.sum((1, 2)) // NP; pos_r = -((-Rg.sum((1, 2))) // NP) + 1
    tot = Qg.sum((0, 1, 2)); tb = Qg.sum((0, 1)); rtot = int(Rg.sum()); rb = Rg.sum((0, 1))
    tok_c = (tb * K - tot) // NT; tok_r = -((-(K * rb + rtot)) // NT) + 1
    lamv = np.array([0 if j == 0 else lamI(int(lam30[a, b, j])) for a, b, j in atoms], dtype=I64)
    lam20 = np.array([0 if j == 0 else lamP(int(lam30[a, b, j])) for a, b, j in atoms], dtype=I64)
    qM = Box(tok_c[bb] + pos_c[jj], tok_r[bb] + pos_r[jj])
    QmM = sub(Qv, qM)
    # denominators
    Gvk = bdot(vx["Pv"], Pk)                                             # [vertex, atom]
    vvlo, vvhi = bdot(vx["Pv"], vx["Pv"])
    dneg = np.zeros(na, I64); md2 = np.zeros(na, I64)
    for n in range(na):
        j = jj[n]
        if j == 0:
            continue
        vs = np.array([t * T + k for t in range(K) for k in range(j + 1) if k != j - 1]); b_ = vb[n]
        dneg[n] = max(0, int((Gvk[1][b_, n] - Gvk[0][vs, n]).max()))
        md2[n] = max(0, int((np.diagonal(vvhi)[vs] - 2 * vvlo[vs, b_] + vvhi[b_, b_]).max()))
    maxd = np.array([isqrt(int(m) * S) + 1 for m in md2], dtype=I64)                  # maxd^2 >= md2 * 2^P  (scale P)
    pkn = np.array([isqrt(int(m) * S) + 1 for m in np.maximum(n2hi, 0)], dtype=I64)    # pkn^2 >= n2hi * 2^P
    Lnum = n2lo - ce(lamv * dneg, P)
    Llo = np.where(Lnum > 0, (Lnum * S) // (64 * shi), 0)
    rad = pkn + ce(lamv * maxd, P)
    def sup_of(rd: int) -> int:
        v = 100000 * rd * rd + 64 * S * S; s = isqrt(v // 6400000)
        while 6400000 * s * s < v:
            s += 1
        return s
    Sup = np.array([sup_of(int(x)) for x in rad], dtype=I64)
    good = Llo > 0
    rsl, rsh = recip(np.maximum(Llo, 1), Sup)
    box = dict(kap=kap, Pk=Pk, nbar=nbar, ell=ell, Qv=Qv, Kv=Kv, AQ=AQ, AK=AK, wK=wK, wQ=wQ, QmM=QmM, qM=qM)
    sc = dict(n2lo=n2lo, n2hi=n2hi, slo=slo, shi=shi, ilo=ilo, ihi=ihi, dneg=dneg, md2=md2, maxd=maxd, pkn=pkn, Lnum=Lnum, Llo=Llo,
              rad=rad, Sup=Sup, good=good, rsl=rsl, rsh=rsh, cl=rsl - ihi, ch=rsh - ilo, lam20=lam20)
    for nm, bx in list(box.items()) + list(vx.items()):
        assert int(np.abs(bx.c).max()) < CMAX, nm
    from fiveax.explain.cert_l1 import ints
    wt: dict[str, Any] = dict(OVc=OVc, Qc=Qc, Kc=Kc, Qr=Qr, Kr=Kr, g2=g2, b2=b2, qpos=Box(pos_c, pos_r), qtok=Box(tok_c, tok_r))
    for nm, arr in (("v", W.Wv[0]), ("o", W.Wo[0]), ("q", W.Wq[1]), ("k", W.Wk[1]), ("g", W.ln[1][0]), ("b", W.ln[1][1])):
        wt[nm + "I"], wt["s" + nm] = ints(np.asarray(arr))
    return Cert(T=T, K=K, imax=imax, atoms=atoms, lam=lamv, vb=vb, box=box, sc=sc, vx=vx, wt=wt)


def vset(j: int, K: int, T: int) -> Arr:
    return np.array([t * T + k for t in range(K) for k in range(j + 1) if k != j - 1], dtype=np.int64) if j >= 1 else np.zeros(0, np.int64)


def row_bounds(C: Cert, i: int, b: int) -> tuple[Arr, Arr, Arr]:
    """Bounds [lo, hi] (scale P) of s_net - S_M for the 8 query atoms (a, b, i), a = 0..7, against every key atom with j <= i.
    Returns (lo [8, nk], hi [8, nk], key atom indices [nk]). Mirrors the Lean row check."""
    K, T = C.K, C.T; B, sc, vx = C.box, C.sc, C.vx
    qas = np.array([aidx(K, a, b, i) for a in range(K)])
    ka = np.array([n for n in range(len(C.atoms)) if C.atoms[n][2] <= i and (C.atoms[n][2] >= 1 or C.atoms[n][0] == C.atoms[n][1])])
    jk = np.array([C.atoms[n][2] for n in ka]); bk = C.vb[ka]
    def sel(bx: Box, idx: Arr) -> Box:
        return Box(bx.c[idx], bx.r[idx])
    STR = bdot(sel(B["QmM"], qas), sel(B["Kv"], ka))
    N0 = bdot(sel(B["wK"], qas), sel(B["Pk"], ka))
    M0l, M0h = bdot(sel(B["wQ"], ka), sel(B["Pk"], qas)); M0 = (M0l.T, M0h.T)
    Gkk = bdot(sel(B["AQ"], qas), sel(B["AK"], ka))
    TK = bdot(sel(B["wK"], qas), vx["Pv"])                       # [8, nv]
    Vi = vset(i, K, T)
    TQ = bdot(sel(B["wQ"], ka), sel(vx["Pv"], Vi))               # [nk, |Vi|]
    Gvk2 = bdot(sel(vx["AQv"], Vi), sel(B["AK"], ka))            # [|Vi|, nk]
    Gkv = bdot(sel(B["AQ"], qas), vx["AKv"])                     # [8, nv]
    Gvv = bdot(vx["AQv"], vx["AKv"])                             # [nv, nv]
    lam = C.lam; lq = lam[qas]; lk = lam[ka]
    def vmax_k(row_hi: Arr, row_lo: Arr) -> tuple[Arr, Arr]:
        """per key: (max over V(j_k) of row_hi, min over V(j_k) of row_lo); 0 when V empty."""
        mx = np.zeros(len(ka), I64); mn = np.zeros(len(ka), I64)
        for u, n in enumerate(ka):
            vs = vset(int(jk[u]), K, T)
            if len(vs):
                mx[u] = row_hi[vs].max(); mn[u] = row_lo[vs].min()
        return mx, mn
    lo = np.zeros((K, len(ka)), I64); hi = np.zeros((K, len(ka)), I64)
    # query-row quantities that do not depend on a
    tqh = TQ[1].max(1); tql = TQ[0].min(1)                                         # [nk]
    g2h = Gvk2[1].max(0); g2l = Gvk2[0].min(0)                                     # [nk]
    m1h = np.zeros(len(ka), I64); m1l = np.zeros(len(ka), I64); m2h = np.zeros(len(ka), I64); m2l = np.zeros(len(ka), I64)
    for u in range(len(ka)):
        vs = vset(int(jk[u]), K, T)
        if len(vs):
            m1h[u] = Gvv[1][np.ix_(Vi, vs)].max(); m1l[u] = Gvv[0][np.ix_(Vi, vs)].min()
        m2h[u] = (-Gvv[0][Vi, bk[u]]).max(); m2l[u] = (-Gvv[1][Vi, bk[u]]).min()
    for ia, qa in enumerate(qas):
        if not sc["good"][qa]:
            lo[ia] = -(1 << 50); hi[ia] = 1 << 50; continue
        bi = C.vb[qa]
        # K term
        vmx, vmn = vmax_k(TK[1][ia], TK[0][ia])
        dKh = np.where(jk == 0, 0, np.maximum(0, vmx - TK[0][ia, bk])); dKl = np.where(jk == 0, 0, np.minimum(0, vmn - TK[1][ia, bk]))
        Nh = N0[1][ia] + ce(lk * dKh, P); Nl = N0[0][ia] + fl(lk * dKl, P)
        gk = sc["good"][ka]
        rl, rh = ratio(Nl, Nh, np.maximum(sc["Llo"][ka], 1), sc["Sup"][ka])
        f0l, f0h = ivmul((N0[0][ia], N0[1][ia]), (sc["ilo"][ka], sc["ihi"][ka]))
        Kl, Kh = rl - f0h, rh - f0l
        # Q term
        TQb = bdot(sel(B["wQ"], ka), sel(vx["Pv"], np.array([bi])))
        dQh = np.maximum(0, tqh - TQb[0][:, 0]); dQl = np.minimum(0, tql - TQb[1][:, 0])
        Mh = M0[1][ia] + ce(lq[ia] * dQh, P); Ml = M0[0][ia] + fl(lq[ia] * dQl, P)
        ql_, qh_ = ratio(Ml, Mh, np.full(len(ka), sc["Llo"][qa]), np.full(len(ka), sc["Sup"][qa]))
        g0l, g0h = ivmul((M0[0][ia], M0[1][ia]), (np.full(len(ka), sc["ilo"][qa]), np.full(len(ka), sc["ihi"][qa])))
        Ql, Qh = ql_ - g0h, qh_ - g0l
        # X term: T1 (vertex pairs, decoupled), T2, T3, T4
        m3mx, m3mn = vmax_k(-Gvv[0][bi], -Gvv[1][bi])
        Th = np.where(jk == 0, 0, np.maximum(0, m1h + m2h + m3mx + Gvv[1][bi, bk]))
        Tl = np.where(jk == 0, 0, np.minimum(0, m1l + m2l + m3mn + Gvv[0][bi, bk]))
        ll = ce(lq[ia] * lk, P)
        T1n = (fl(Tl * ll, P), ce(Th * ll, P))
        rr = ivmul((np.full(len(ka), sc["rsl"][qa]), np.full(len(ka), sc["rsh"][qa])), (sc["rsl"][ka], sc["rsh"][ka]))
        T1 = ivmul(T1n, rr)
        G2bl, G2bh = bdot(sel(vx["AQv"], np.array([bi])), sel(B["AK"], ka))
        t2h = np.maximum(0, g2h - G2bl[0]); t2l = np.minimum(0, g2l - G2bh[0])
        t2 = (fl(lq[ia] * t2l, P), ce(lq[ia] * t2h, P))
        T2 = ivmul(ivmul(t2, (np.full(len(ka), sc["rsl"][qa]), np.full(len(ka), sc["rsh"][qa]))), (sc["cl"][ka], sc["ch"][ka]))
        g3mx, g3mn = vmax_k(Gkv[1][ia], Gkv[0][ia])
        t3h = np.where(jk == 0, 0, np.maximum(0, g3mx - Gkv[0][ia, bk])); t3l = np.where(jk == 0, 0, np.minimum(0, g3mn - Gkv[1][ia, bk]))
        t3 = (fl(lk * t3l, P), ce(lk * t3h, P))
        T3 = ivmul(ivmul(t3, (sc["rsl"][ka], sc["rsh"][ka])), (np.full(len(ka), sc["cl"][qa]), np.full(len(ka), sc["ch"][qa])))
        T4 = ivmul(ivmul((np.full(len(ka), sc["cl"][qa]), np.full(len(ka), sc["ch"][qa])), (sc["cl"][ka], sc["ch"][ka])), (Gkk[0][ia], Gkk[1][ia]))
        L = STR[0][ia] + Kl + Ql + T1[0] + T2[0] + T3[0] + T4[0]; H = STR[1][ia] + Kh + Qh + T1[1] + T2[1] + T3[1] + T4[1]
        bad = ~gk
        lo[ia] = np.where(bad, -(1 << 50), L); hi[ia] = np.where(bad, 1 << 50, H)
    return lo, hi, ka


__all__ = ["build", "row_bounds", "Cert", "Box", "bdot", "aidx", "bkt", "lamP", "P", "S"]
