"""FC2 outward-rounded interval arithmetic in float64 (vectorised). Every endpoint is a float64 = a dyadic rational, so an interval is a
pair of rationals that encloses the exact real value.

Rounding model: IEEE-754 binary64, round-to-nearest. + - * / and sqrt are correctly rounded (error <= 1/2 ulp), so widening each result
by one ulp outward (np.nextafter) is sound. numpy's exp is not guaranteed correctly rounded: results are widened by 4 ulp relative
(documented assumption; glibc exp has error < 1 ulp). Matrix products with a point matrix use
midpoint-radius arithmetic plus the standard bound |fl(m @ W) - m @ W| <= gamma_n (|m| @ |W|), gamma_n = n u / (1 - n u), u = 2^-53."""
from __future__ import annotations
from typing import Any
import numpy as np

Arr = np.ndarray[Any, Any]
import os
DT = np.longdouble if os.environ.get('FC_IV_LONG') else np.float64      # FC_IV_LONG=1: x87 80-bit extended (64-bit mantissa)
U = float(np.finfo(DT).eps) / 2
EXP_REL = 4 * U                      # 4 ulp; glibc exp/expl error < 1 ulp


def dn(x: Arr) -> Arr:
    return np.nextafter(x, -np.inf)


def up(x: Arr) -> Arr:
    return np.nextafter(x, np.inf)


class I:
    __slots__ = ("lo", "hi")

    def __init__(self, lo: Any, hi: Any = None):
        self.lo = np.asarray(lo, DT); self.hi = np.asarray(lo if hi is None else hi, DT)

    # --- arithmetic
    def __add__(self, o: Any) -> "I":
        o = o if isinstance(o, I) else I(o); return I(dn(self.lo + o.lo), up(self.hi + o.hi))
    __radd__ = __add__

    def __neg__(self) -> "I":
        return I(-self.hi, -self.lo)

    def __sub__(self, o: Any) -> "I":
        o = o if isinstance(o, I) else I(o); return I(dn(self.lo - o.hi), up(self.hi - o.lo))

    def __rsub__(self, o: Any) -> "I":
        return I(o) - self

    def __mul__(self, o: Any) -> "I":
        o = o if isinstance(o, I) else I(o)
        p = np.stack(np.broadcast_arrays(self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi))
        return I(dn(p.min(0)), up(p.max(0)))
    __rmul__ = __mul__

    def __truediv__(self, o: Any) -> "I":
        o = o if isinstance(o, I) else I(o)
        assert (o.lo > 0).all(), "interval division needs a positive denominator"
        p = np.stack(np.broadcast_arrays(self.lo / o.lo, self.lo / o.hi, self.hi / o.lo, self.hi / o.hi))
        return I(dn(p.min(0)), up(p.max(0)))

    def __rtruediv__(self, o: Any) -> "I":
        return I(o) / self

    def __getitem__(self, k: Any) -> "I":
        return I(self.lo[k], self.hi[k])

    @property
    def shape(self) -> tuple[int, ...]:
        return self.lo.shape

    def sum(self, axis: int) -> "I":
        n = self.lo.shape[axis]; g = n * U / (1 - n * U)
        s_lo, s_hi = self.lo.sum(axis), self.hi.sum(axis)
        e_lo = g * np.abs(self.lo).sum(axis); e_hi = g * np.abs(self.hi).sum(axis)
        return I(dn(s_lo - e_lo), up(s_hi + e_hi))

    def mid(self) -> Arr:
        return 0.5 * (self.lo + self.hi)

    def width(self) -> Arr:
        return self.hi - self.lo


def sq(x: I) -> I:
    """x^2 (tight: handles intervals straddling 0)."""
    a, b = np.abs(x.lo), np.abs(x.hi); lo = np.where((x.lo <= 0) & (x.hi >= 0), 0.0, np.minimum(a, b) ** 2)
    return I(dn(lo), up(np.maximum(a, b) ** 2))


def sqrt(x: I) -> I:
    assert (x.lo >= 0).all(); return I(dn(np.sqrt(x.lo)), up(np.sqrt(x.hi)))


def exp(x: I) -> I:
    return I(dn(np.exp(x.lo) * (1 - EXP_REL)), up(np.exp(x.hi) * (1 + EXP_REL)))


def absv(x: I) -> I:
    lo = np.where((x.lo <= 0) & (x.hi >= 0), 0.0, np.minimum(np.abs(x.lo), np.abs(x.hi))); return I(lo, np.maximum(np.abs(x.lo), np.abs(x.hi)))


def imax(x: I, axis: int) -> I:
    return I(x.lo.max(axis), x.hi.max(axis))


def maximum(a: I, b: I) -> I:
    return I(np.maximum(a.lo, b.lo), np.maximum(a.hi, b.hi))


def minimum(a: I, b: I) -> I:
    return I(np.minimum(a.lo, b.lo), np.minimum(a.hi, b.hi))


def matmul(x: I, W: Arr) -> I:
    """x @ W for an interval x [..., n] and a point matrix W [n, m]."""
    W = np.asarray(W, DT); n = W.shape[0]; g = n * U / (1 - n * U)
    m = 0.5 * (x.lo + x.hi); r = up(m - x.lo); r = np.maximum(r, up(x.hi - m))
    c = m @ W; aW = np.abs(W)
    rad = up(r @ aW + g * (np.abs(m) @ aW) + g * (r @ aW)) * (1 + 4 * n * U)
    return I(dn(c - rad), up(c + rad))


def dot_last(x: I, y: I) -> I:
    """sum over the last axis of x * y (broadcast)."""
    return (x * y).sum(-1)


def pt(a: Any) -> I:
    return I(np.asarray(a, DT))


def bmm(x: I, y: I, sub: str) -> I:
    """einsum(sub, x, y) for intervals via midpoint-radius, with rounding error gamma_n on all three products (n = contracted length)."""
    xm, ym = x.mid(), y.mid(); xr = up(np.maximum(xm - x.lo, x.hi - xm)); yr = up(np.maximum(ym - y.lo, y.hi - ym))
    n = x.lo.shape[-1]; g = (n + 2) * U / (1 - (n + 2) * U)
    c = np.einsum(sub, xm, ym); ax, ay = np.abs(xm), np.abs(ym)
    rad = np.einsum(sub, ax, yr) + np.einsum(sub, xr, ay) + np.einsum(sub, xr, yr)
    rad = up((rad + g * (np.einsum(sub, ax, ay) + rad)) * (1 + 4 * (n + 2) * U))
    return I(dn(c - rad), up(c + rad))


def chol_psd(Mlo: Arr, Mhi: Arr) -> bool:
    """True only if every symmetric matrix in [Mlo, Mhi] is positive definite (interval Cholesky, outward rounded; Alefeld-Mayer)."""
    n = Mlo.shape[0]; L: list[list[I]] = [[I(0.0)] * n for _ in range(n)]
    for j in range(n):
        s = I(Mlo[j, j], Mhi[j, j])
        for k in range(j):
            s = s - sq(L[j][k])
        if s.lo <= 0:
            return False
        L[j][j] = sqrt(s)
        for i in range(j + 1, n):
            t = I(Mlo[i, j], Mhi[i, j])
            for k in range(j):
                t = t - L[i][k] * L[j][k]
            L[i][j] = t / L[j][j]
    return True


def opnorm_cert(X: I, c: float) -> bool:
    """certify ||X||_op <= c for every X in the interval matrix: c^2 I - X^T X positive definite."""
    G = bmm(I(X.lo.T.copy(), X.hi.T.copy()), I(X.lo.T.copy(), X.hi.T.copy()), "ik,jk->ij")
    n = G.lo.shape[0]; cc = I(np.full(n, c)) * I(np.full(n, c))
    Mlo = -G.hi; Mhi = -G.lo; Mlo[np.arange(n), np.arange(n)] = dn(cc.lo - G.hi[np.arange(n), np.arange(n)]); Mhi[np.arange(n), np.arange(n)] = up(cc.hi - G.lo[np.arange(n), np.arange(n)])
    return chol_psd(Mlo, Mhi)


def sqrt_nn(x: I) -> I:
    """sqrt of a quantity known to be >= 0 (a sum of squares): the lower endpoint is clamped at 0."""
    assert (x.hi >= 0).all(); return I(dn(np.sqrt(np.maximum(x.lo, 0.0))), up(np.sqrt(x.hi)))
