"""The seed-generic loaders of fiveax/fc/e_mirror.py agree with the seed-0 loaders they generalise, and read seed 1."""
from __future__ import annotations

import dataclasses

from fiveax.fc import e_mirror as m


def test_load_theta_seed0_matches() -> None:
    assert m.load_theta(0) == m.load_theta0()


def test_load_D_seed0_matches() -> None:
    th, _ = m.load_theta0()
    a, b = m.load_D(0, th), m.load_D0(th)
    for f in dataclasses.fields(a):
        assert getattr(a, f.name) == getattr(b, f.name), f.name


def test_seed1_scales() -> None:
    w, a8 = m.w_scales(1), m.a8_scales(1)
    assert (w["Wv"], w["Wk2"], w["Vp"]) == (38, 36, 65)
    assert (a8["sq"], a8["sk"]) == (36, 35)
