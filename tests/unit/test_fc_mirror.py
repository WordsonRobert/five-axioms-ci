"""Enclosure tests for the integer primitives of fiveax/fc/e_mirror.py (the Python transliteration of the Lean E_s).

The Lean soundness proofs guarantee these enclosures for the Lean definitions; here they check that the transliteration keeps
the same semantics (Euclidean division, floor/ceil, outward rounding) on random inputs at scale 2^-P."""
from __future__ import annotations

import math
import random
from fractions import Fraction

from fiveax.fc import e_mirror as m

P = 64
S = 2 ** P


def _iv(rng: random.Random, lo: float, hi: float) -> tuple[Fraction, m.Iv]:
    x = Fraction(rng.uniform(lo, hi))
    return x, m.ofQ(P, x)


def test_ediv_is_euclidean() -> None:
    for a in range(-20, 21):
        for b in range(-7, 8):
            q = m.ediv(a, b)
            if b == 0:
                assert q == 0
            else:
                r = a - b * q
                assert 0 <= r < abs(b)


def test_floor_ceil() -> None:
    for q in [Fraction(7, 3), Fraction(-7, 3), Fraction(4), Fraction(-4), Fraction(1, 10 ** 30)]:
        assert m.floorq(q) == math.floor(q) and m.ceilq(q) == math.ceil(q)


def test_interval_ops_enclose() -> None:
    rng = random.Random(0)
    for _ in range(300):
        x, I = _iv(rng, -50, 50)
        y, J = _iv(rng, -50, 50)
        assert I[0] <= x * S <= I[1]
        lo, hi = m.iv_mul(P, I, J)
        assert lo <= x * y * S <= hi
        z, K = _iv(rng, 0.01, 50)
        lo, hi = m.iv_recip(P, K)
        assert lo <= S / z <= hi
        lo, hi = m.iv_sqrt(P, K)
        assert lo ** 2 <= z * S * S and z * S * S <= hi ** 2


def test_exp_encloses() -> None:
    rng = random.Random(1)
    for _ in range(40):
        x, I = _iv(rng, -30, 3)
        lo, hi = m.expI(P, I)
        e = math.exp(float(x)) * S
        assert lo <= e * (1 + 1e-12) and e * (1 - 1e-12) <= hi
        assert hi - lo <= max(1e-9 * e, 64)
