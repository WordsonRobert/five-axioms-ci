"""A9 Tier 1' twin (explain/PREREG_A9.md): sound per-cell bounds epsHat on ||net(c,i) - M(c,i)||_inf for attn_only.Transformer (A0).

Exact integer arithmetic: every real quantity is enclosed in dyadic intervals at scale 2^-P (numpy int64, outward rounding, overflow-asserted);
square roots are integer square roots rounded outward; matrix norms are exact-integer upper bounds. The only non-integer step is exp(osc),
which is bounded above by float exp with a relative margin of 1e-9 (documented in AMENDMENTS).

Bound (method N, norm chain), for query tuple (a, b, i) = (x_{i-1}, x_i, i) and a set of allowed key tuples:
  rho1_j = lam_j * D1_j                 layer-1 leak displacement (A8 table lam)
  e2_j   = |g2|max * 16 rho1 / (8 sig_j - rho1)            ||LN2(h1_j) - G_j||   (ln0_perturb), capped at 16 |g2|max
  delta_j = s_net - s_M  in  [sigma_j - eta_j, sigma_j + eta_j],  sigma_j = (Q2_i - qM_i).K2_j,
            eta_j = e2_i |K2_j Wq^T|/8 + e2_j |Q2_i Wk^T| + e2_i e2_j |Wq Wk^T|/8
  ||a2 - aM||_1 <= min(e^osc - 1, 2),   osc = max(sigma + eta) - min(sigma - eta)
  rho = rho1_i + max e2_j |OV2|op + ||a2 - aM||_1 * max_j |Vt_j - c|
  |logit diff_y| <= min(16 rho / (8 sigf - rho), 16) * |gf * U_y|,   sigf <= sig(R_i + sum aM Vt) via a separating direction.
Method B replaces the value-mix term by componentwise boxes. Both are sound; PREREG_A9 selects by coverage."""
from __future__ import annotations
import math
from dataclasses import dataclass
from fractions import Fraction
from typing import Any
import numpy as np

P = 20
S = 1 << P
I64 = np.int64
Arr = np.ndarray[Any, Any]
EPS_LO = (S * S) // 100000                  # floor(1e-5 * 2^(2P))
EPS_HI = -((-(S * S)) // 100000)
BUCKETS = (0.05, 0.1, 0.2, 0.5, 1.0)
REGIMES = ((0, 0), (1, 1), (2, 4), (5, 9), (10, 10 ** 9))


def ok(x: Arr, bits: int) -> Arr:
    assert np.abs(x).max(initial=0) < (1 << bits), f"overflow guard {bits}"
    return x


@dataclass
class IV:
    lo: Arr
    hi: Arr

    def __add__(self, o: "IV") -> "IV":
        return IV(self.lo + o.lo, self.hi + o.hi)

    def __sub__(self, o: "IV") -> "IV":
        return IV(self.lo - o.hi, self.hi - o.lo)

    def __getitem__(self, k: Any) -> "IV":
        return IV(self.lo[k], self.hi[k])

    def mid_rad(self) -> tuple[Arr, Arr]:
        """Integer midpoints and an outward Euclidean radius (scale 2^-P) over the last axis."""
        m = (self.lo + self.hi) >> 1; r = np.maximum(self.hi - m, m - self.lo)
        return m, isqrt_up((ok(r, 28) ** 2).sum(-1))

    def norm_up(self) -> Arr:
        a = np.maximum(np.abs(self.lo), np.abs(self.hi))
        return isqrt_up((ok(a, 28) ** 2).sum(-1))


def isqrt_up(v: Arr) -> Arr:
    return np.array([math.isqrt(int(x)) + 1 for x in np.ravel(v)], dtype=I64).reshape(np.shape(v))


def fl(x: Arr, sh: int) -> Arr:
    return x >> sh


def ce(x: Arr, sh: int) -> Arr:
    return -((-x) >> sh)


def exact_iv(w: Arr) -> IV:
    """Float32-exact array -> interval at scale 2^-P (w * 2^P is exact in float64)."""
    v = np.asarray(w, dtype=np.float64) * S
    return IV(np.floor(v).astype(I64), np.ceil(v).astype(I64))


def matvec(X: IV, W: IV, chunk: int = 256) -> IV:
    """Rows of X (n, d) times W (d, e), outward rounded."""
    ok(X.lo, 31); ok(X.hi, 31); ok(W.lo, 21); ok(W.hi, 21)
    n = X.lo.shape[0]; e = W.lo.shape[1]; lo = np.empty((n, e), I64); hi = np.empty((n, e), I64)
    for s in range(0, n, chunk):
        xl, xh = X.lo[s:s + chunk, :, None], X.hi[s:s + chunk, :, None]
        p = np.stack([xl * W.lo[None], xl * W.hi[None], xh * W.lo[None], xh * W.hi[None]])
        lo[s:s + chunk] = fl(p.min(0), P).sum(1); hi[s:s + chunk] = ce(p.max(0), P).sum(1)
    return IV(lo, hi)


def emul(X: IV, g: IV) -> IV:
    p = np.stack([X.lo * g.lo, X.lo * g.hi, X.hi * g.lo, X.hi * g.hi])
    return IV(fl(p.min(0), P), ce(p.max(0), P))


def layernorm(X: IV, g: IV, b: IV) -> tuple[IV, Arr]:
    """Interval LN (eps = 1e-5) of rows of X; also returns a lower bound on sqrt(var + eps) (scale 2^-P)."""
    d = X.lo.shape[-1]; ok(X.lo, 30); ok(X.hi, 30)
    mlo = fl(X.lo.sum(-1, keepdims=True), int(math.log2(d))); mhi = ce(X.hi.sum(-1, keepdims=True), int(math.log2(d)))
    cl, ch = X.lo - mhi, X.hi - mlo
    sql = np.where(cl > 0, cl * cl, np.where(ch < 0, ch * ch, 0)); sqh = np.maximum(cl * cl, ch * ch)
    ok(sqh.sum(-1), 62)
    vlo = fl(sql.sum(-1), int(math.log2(d))) + EPS_LO; vhi = ce(sqh.sum(-1), int(math.log2(d))) + EPS_HI
    slo = np.array([math.isqrt(int(v)) for v in vlo.ravel()], dtype=I64).reshape(vlo.shape)
    shi = isqrt_up(vhi)
    sl, sh = slo[..., None], shi[..., None]
    ok(cl, 31); ok(ch, 31)
    lo = np.where(cl >= 0, (cl << P) // sh, (cl << P) // sl)
    hi = np.where(ch >= 0, -((-(ch << P)) // sl), -((-(ch << P)) // sh))
    return emul(IV(lo, hi), g) + b, slo


def frac_ints(w: Arr) -> tuple[list[list[int]], int]:
    fr = [[Fraction(float(np.float32(x))) for x in row] for row in w]
    s = max(f.denominator.bit_length() - 1 for row in fr for f in row)
    return [[int(f * (1 << s)) for f in row] for row in fr], s


def opnorm_up(Mf: Arr, Nf: Arr | None = None) -> int:
    """Exact-integer upper bound (scale 2^-P) on ||M||op, M = Mf (or Mf @ Nf): min(Frobenius, sqrt(Gershgorin of M^T M))."""
    A, sa = frac_ints(Mf)
    if Nf is not None:
        B, sb = frac_ints(Nf)
        Bt = list(zip(*B)); A = [[sum(x * y for x, y in zip(r, c)) for c in Bt] for r in A]; sa += sb
    fro2 = sum(x * x for r in A for x in r)
    cols = list(zip(*A)); gram = [[sum(x * y for x, y in zip(ci, cj)) for cj in cols] for ci in cols]
    gers = max(sum(abs(v) for v in row) for row in gram)
    best = min(fro2, gers)                                      # ||M||op^2 <= best / 2^(2 sa)
    return -((-math.isqrt(best * (1 << (2 * P))) - 1) // (1 << sa))  # ceil(sqrt(best) * 2^P / 2^sa) (+1 for isqrt floor)


@dataclass
class Tables:
    T: int; K: int
    key_pos: Arr; key_a: Arr; key_t: Arr          # key tuples (a', t, j); j = 0 tuples have a' = t
    lam: Arr                                      # float table [a, b, j] (A8), 0 at j = 0
    sigma_lo: Arr; sigma_hi: Arr                  # [query, key] scale P
    eta: Arr                                      # [query, key]
    e2: Arr; rho1: Arr; nu: Arr                   # per tuple (query tuples = key tuples)
    vt_dev: Arr                                   # [key, d] componentwise |Vt - c| upper bounds
    ov2_col: Arr                                  # [d] column norms of OV2 (scale P)
    ov2_op: int
    gam: Arr; wnorm: Arr                          # separating-direction data: gam[query, key], ||w_query||
    gU: int                                       # max_y ||gf * U_y|| (scale P)


def build(W: Any, lam_int: Arr, T: int) -> Tables:
    """W: mech_ln.W of the checkpoint (float64 copies of float32 weights). lam_int: A8 table [a, b, i] at scale 2^-30."""
    K, d = W.E.shape
    E, Pm = exact_iv(W.E), exact_iv(W.P[:T])
    (g1, b1), (g2, b2), (gf, bf) = [(exact_iv(g), exact_iv(b)) for g, b in W.ln]
    Wq1, Wk1, Wv1, Wo1 = (exact_iv(m) for m in (W.Wq[0], W.Wk[0], W.Wv[0], W.Wo[0]))
    Wq2, Wk2, Wv2, Wo2 = (exact_iv(m) for m in (W.Wq[1], W.Wk[1], W.Wv[1], W.Wo[1]))
    h0 = IV((E.lo[:, None] + Pm.lo[None]).reshape(-1, d), (E.hi[:, None] + Pm.hi[None]).reshape(-1, d))   # [(t, k)]
    u1, _ = layernorm(h0, g1, b1)
    v1 = matvec(matvec(u1, Wv1), Wo1)                                                                          # [(t, k)]
    v1l, v1h = v1.lo.reshape(K, T, d), v1.hi.reshape(K, T, d)
    # key/query tuples: j = 0 -> (t, t, 0); j >= 1 -> (a', t, j)
    tup = [(t, t, 0) for t in range(K)] + [(a, t, j) for j in range(1, T) for a in range(K) for t in range(K)]
    ka = np.array([x[0] for x in tup]); kt = np.array([x[1] for x in tup]); kp = np.array([x[2] for x in tup])
    pj = np.maximum(kp - 1, 0)
    R = IV(E.lo[kt] + Pm.lo[kp] + v1l[ka, pj], E.hi[kt] + Pm.hi[kp] + v1h[ka, pj])
    G, sigR = layernorm(R, g2, b2)
    K2 = matvec(G, Wk2); Q2r = matvec(G, Wq2); Q2 = IV(fl(Q2r.lo, 3), ce(Q2r.hi, 3))
    Vt = matvec(matvec(G, Wv2), Wo2)
    # read-off query qM(b, i) = q_tok[b] + q_pos[i]  (exact means of Q2 over the (a, b, i) grid, j >= 1 grid includes j = 0 as R1[a,b,0])
    # mech_ln uses Q2 over all a for every (b, i), including i = 0 where R1[a, b, 0] = h0(b,0) + LN1(h0(a,0))OV1.
    R0 = IV(E.lo[None, :, None] + Pm.lo[None, None, :1] + v1l[:, None, :1], E.hi[None, :, None] + Pm.hi[None, None, :1] + v1h[:, None, :1])
    G0, _ = layernorm(IV(R0.lo.reshape(-1, d), R0.hi.reshape(-1, d)), g2, b2)
    Q20r = matvec(G0, Wq2); Q20 = IV(fl(Q20r.lo, 3).reshape(K, K, d), ce(Q20r.hi, 3).reshape(K, K, d))
    full = IV(np.zeros((K, K, T, d), I64), np.zeros((K, K, T, d), I64))
    full.lo[:, :, 0], full.hi[:, :, 0] = Q20.lo, Q20.hi
    idx = np.arange(K, len(tup)); full.lo[ka[idx], kt[idx], kp[idx]] = Q2.lo[idx]; full.hi[ka[idx], kt[idx], kp[idx]] = Q2.hi[idx]
    qpos = IV(fl(full.lo.sum((0, 1)), 6), ce(full.hi.sum((0, 1)), 6))                     # [T, d]  mean over 64 (a, b)
    n_all = K * K * T
    gm_lo = Fraction(1, n_all); del gm_lo
    tot_lo, tot_hi = full.lo.sum((0, 1, 2)), full.hi.sum((0, 1, 2))
    tb_lo, tb_hi = full.lo.sum((0, 2)), full.hi.sum((0, 2))                              # [K, d] sums over K*T
    qtok = IV((tb_lo * K - tot_hi) // (K * K * T), -((-(tb_hi * K - tot_lo)) // (K * K * T)))
    qM = IV(qtok.lo[kt] + qpos.lo[kp], qtok.hi[kt] + qpos.hi[kp])
    dQ = Q2 - qM
    # sigma = dQ_i . K2_j
    mq, rq = dQ.mid_rad(); mk, rk = K2.mid_rad(); ok(mq, 27); ok(mk, 27)
    nq, nk = IV(mq, mq).norm_up(), IV(mk, mk).norm_up()
    prod = mq @ mk.T
    tau = ce(rq[:, None] * nk[None] + nq[:, None] * rk[None] + rq[:, None] * rk[None], P)
    s_lo = fl(prod, P) - tau; s_hi = ce(prod, P) + tau
    # leak displacement, LN2 perturbation
    lam = lam_int.astype(np.float64) / 2 ** 30
    vflat = IV(v1l.reshape(-1, d), v1h.reshape(-1, d)); kpos_v = np.repeat(np.arange(T)[None], K, 0).ravel()
    D1 = np.zeros(len(tup), I64)
    for n_, (a, t, j) in enumerate(tup):
        if j == 0:
            continue
        sel = (kpos_v <= j) & (kpos_v != j - 1)
        D1[n_] = IV(vflat.lo[sel] - v1h[a, j - 1], vflat.hi[sel] - v1l[a, j - 1]).norm_up().max()
    lam_t = np.array([0 if j == 0 else int(lam_int[a, t, j]) for a, t, j in tup], dtype=object)
    rho1 = np.array([-((-(int(l) * int(D))) >> 30) for l, D in zip(lam_t, D1)], dtype=I64)
    g2max = int(np.maximum(np.abs(g2.lo), np.abs(g2.hi)).max())
    e2 = np.empty(len(tup), I64)
    for n_ in range(len(tup)):
        r, s = int(rho1[n_]), int(sigR[n_]); cap = 16 * g2max
        e2[n_] = cap if 8 * s <= r else min(cap, -((-(g2max * 16 * r)) // (8 * s - r)))
    # eta
    alpha = ce(matvec(K2, IV(Wq2.lo.T.copy(), Wq2.hi.T.copy())).norm_up(), 3)              # |K2_j Wq^T| / 8
    beta = matvec(Q2, IV(Wk2.lo.T.copy(), Wk2.hi.T.copy())).norm_up()                       # |Q2_i Wk^T|
    kap = -((-opnorm_up(W.Wq[1], W.Wk[1].T)) >> 3)                                           # |Wq Wk^T|op / 8
    eta = ce(e2[:, None] * alpha[None], P) + ce(beta[:, None] * e2[None], P) + ce(ce(e2[:, None] * e2[None], P) * kap, P)
    # values
    mv, rv = Vt.mid_rad(); c = mv.mean(0).astype(I64)
    dev = IV(Vt.lo - c, Vt.hi - c); nu = dev.norm_up(); vt_dev = np.maximum(np.abs(dev.lo), np.abs(dev.hi))
    ov2_op = opnorm_up(W.Wv[1], W.Wo[1])
    A, sa = frac_ints(W.Wv[1]); B, sb = frac_ints(W.Wo[1]); Bt = list(zip(*B))
    OV = [[sum(x * y for x, y in zip(r, cc)) for cc in Bt] for r in A]
    ov2_col = np.array([-((-math.isqrt(sum(OV[a][e] ** 2 for a in range(d)) * (1 << (2 * P))) - 1) // (1 << (sa + sb))) for e in range(d)], dtype=I64)
    # separating direction for the final LN: w_i = cent(mid R_i + mean Vt); gam[i, j] <= w_i . cent(R_i + Vt_j)
    mR, rR = R.mid_rad()
    def cent(x: Arr) -> Arr:
        out_: Arr = x - (x.sum(-1, keepdims=True) >> 6); return out_
    w = cent(mR + c[None]); ok(w, 27); wn = IV(w, w).norm_up()
    cR, cV = cent(mR), cent(mv)
    base = (w * cR).sum(-1)                                                                  # scale 2P
    cross = w @ cV.T
    # centring is 1-Lipschitz in l2, so |w.cent(err)| <= |w| (rR + rv) (+ rounding of the integer centring, < 1 unit per coordinate)
    slack = wn[:, None] * (rR[:, None] + rv[None] + 8)
    gam = fl(base[:, None] + cross - slack, P)
    gfU = []
    gA, sg = frac_ints(W.ln[2][0][None]); UA, su = frac_ints(W.U.T)
    for y in range(W.U.shape[1]):
        v2 = sum((gA[0][e] * UA[y][e]) ** 2 for e in range(d))
        gfU.append(-((-math.isqrt(v2 * (1 << (2 * P))) - 1) // (1 << (sg + su))))
    return Tables(T=T, K=K, key_pos=kp, key_a=ka, key_t=kt, lam=lam, sigma_lo=s_lo, sigma_hi=s_hi, eta=eta, e2=e2, rho1=rho1, nu=nu,
                  vt_dev=vt_dev, ov2_col=ov2_col, ov2_op=ov2_op, gam=gam, wnorm=wn, gU=max(gfU))


def exp_up(x: float) -> float:
    return math.exp(x) * (1 + 1e-9) + 1e-300


def bounds(tb: Tables, variant: str) -> dict[str, Arr]:
    """epsHat upper bounds (float) per (query tuple, bucket) for methods N and B. inf = query tuple incompatible with the bucket."""
    nt = len(tb.key_pos); kp, ka, kt = tb.key_pos, tb.key_a, tb.key_t; T = tb.T
    lam_t = np.array([0.0 if j == 0 else tb.lam[a, t, j] for a, t, j in zip(ka, kt, kp)])
    up = tb.sigma_hi + tb.eta; dn = tb.sigma_lo - tb.eta
    res = {m: np.full((nt, len(BUCKETS)), np.inf) for m in ("N", "B")}
    for bi, L in enumerate(BUCKETS):
        for b in range(tb.K):
            if variant == "phi":
                allowed = lam_t <= L + 1e-15
            else:
                allowed = ~((ka == b) & (kp >= 1)) | (lam_t <= L + 1e-15)
            qs = np.nonzero(kt == b)[0]
            # position-wise maxima over allowed keys, then prefix over positions < i
            def pref(v: Arr) -> Arr:
                pm = np.full((T,) + v.shape[1:], np.iinfo(I64).min, I64)
                for k in range(T):
                    m = allowed & (kp == k)
                    if m.any():
                        pm[k] = v[m].max(0)
                out_: Arr = np.maximum.accumulate(pm, 0); return out_
            Pe2, Pnu, Pdev = pref(tb.e2), pref(tb.nu), pref(tb.vt_dev)
            mask = allowed[None] & (kp[None] < kp[qs][:, None])
            U = np.where(mask, up[qs], np.iinfo(I64).min).max(1); D = np.where(mask, dn[qs], np.iinfo(I64).max).min(1)
            G = np.where(mask, tb.gam[qs], np.iinfo(I64).max).min(1)
            for n_, q in enumerate(qs):
                a, i = ka[q], kp[q]
                own_ok = i == 0 or lam_t[q] <= L + 1e-15 if variant == "phi" else (i == 0 or a != b or lam_t[q] <= L + 1e-15)
                if not own_ok:
                    continue
                has = i >= 1
                hi_ = max(int(U[n_]), int(up[q, q])) if has else int(up[q, q]); lo_ = min(int(D[n_]), int(dn[q, q])) if has else int(dn[q, q])
                osc = (hi_ - lo_) / S
                tv = min(exp_up(osc) - 1, 2.0) if has else 0.0
                e2v = max(int(Pe2[i - 1]), int(tb.e2[q])) if has else int(tb.e2[q])
                nu = max(int(Pnu[i - 1]), int(tb.nu[q])) if has else int(tb.nu[q])
                dev = np.maximum(Pdev[i - 1], tb.vt_dev[q]) if has else tb.vt_dev[q]
                rhoN = (int(tb.rho1[q]) + e2v * tb.ov2_op / S + tv * nu) * (1 + 1e-12) + 1
                box = int(tb.rho1[q]) + e2v * tb.ov2_col.astype(np.float64) / S + tv * dev.astype(np.float64)
                rhoB = math.sqrt(float((box ** 2).sum())) * (1 + 1e-12) + 1
                gmin = min(int(G[n_]), int(tb.gam[q, q])) if has else int(tb.gam[q, q])
                sigf = S * math.sqrt((gmin / int(tb.wnorm[q])) ** 2 / 64 + 1e-5) if gmin > 0 else S * math.sqrt(1e-5)   # |cent m| >= gmin/|w| (real)
                sigf *= (1 - 1e-12)
                for m, rho in (("N", rhoN), ("B", rhoB)):
                    lnd = 16.0 if 8 * sigf <= rho else min(16.0, 16 * rho / (8 * sigf - rho))
                    res[m][q, bi] = lnd * tb.gU / S * (1 + 1e-12)
    return res


def cell_table(tb: Tables, per_q: Arr, late: set[int]) -> Arr:
    """epsHat[regime, class(0 clean / 1 late), bucket] = max over compatible query tuples."""
    out = np.zeros((len(REGIMES), 2, len(BUCKETS)))
    for r, (lo, _) in enumerate(REGIMES):
        for cl in (0, 1):
            m = (tb.key_pos >= lo) & np.array([(int(p) in late) == bool(cl) for p in tb.key_pos])
            out[r, cl] = np.where(np.isfinite(per_q[m]), per_q[m], -np.inf).max(0) if m.any() else -np.inf
    return out


def phi(x: Arr, lam: Arr) -> tuple[Arr, Arr, Arr]:
    """(count N_c(x_i), Lmax over j<=i, Lmax over matched j<=i) for contexts x [n, T]."""
    n, T = x.shape; K = lam.shape[0]
    cnt = np.zeros((n, K), np.int64); mm = np.zeros((n, K)); N = np.zeros((n, T), np.int64); Lm = np.zeros((n, T)); Lp = np.zeros((n, T))
    run = np.zeros(n); r = np.arange(n)
    for i in range(T):
        if i >= 1:
            cnt[r, x[:, i - 1]] += 1
            li = lam[x[:, i - 1], x[:, i], i]; run = np.maximum(run, li)
            mm[r, x[:, i - 1]] = np.maximum(mm[r, x[:, i - 1]], li)
        N[:, i] = cnt[r, x[:, i]]; Lm[:, i] = run; Lp[:, i] = mm[r, x[:, i]]
    return N, Lm, Lp


def regime_idx(N: Arr) -> Arr:
    out: Arr = np.select([N == 0, N == 1, N <= 4, N <= 9], [0, 1, 2, 3], 4); return out


def bucket_idx(L: Arr) -> Arr:
    out: Arr = np.searchsorted(np.array(BUCKETS), L - 1e-15); return np.minimum(out, len(BUCKETS) - 1)
