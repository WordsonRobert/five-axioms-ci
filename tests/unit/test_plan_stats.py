"""Golden values for fiveax.stats.plan (E-F). Fixed synthetic inputs; any change to a PLAN test changes these numbers."""
import numpy as np
import pytest
from fiveax.stats import plan


def _data():
    rng = np.random.default_rng(1)
    P = rng.dirichlet(np.ones(4), size=(3, 50, 5)); B = rng.dirichlet(np.ones(4), size=(50, 5))
    x4 = np.arange(20.) + rng.normal(0, 2, 20); y4 = np.arange(20.) + rng.normal(0, 2, 20)
    xs = np.repeat(np.log([200, 100, 50, 25.]), 3); ys = np.repeat([10., 14, 18, 22], 3) + rng.normal(0, .5, 12)
    return P, B, x4, y4, xs, ys


def test_golden():
    P, B, x4, y4, xs, ys = _data()
    m = plan.h_bayes_margin(P, B, 3.0, n_boot=2000)
    assert m["ratio"] == pytest.approx(0.9376277352584378, rel=1e-9)
    assert m["ci"] == pytest.approx((0.7787121248738504, 1.1309084925151816), rel=1e-9)
    assert m["p"] == pytest.approx(1 / 2001) and m["pass_"]
    h = plan.h4_loo(x4, y4, n_boot=2000)
    assert h["rho"] == pytest.approx(0.9172932330827066, rel=1e-9)
    assert h["p"] == pytest.approx(6.3502903615628605e-09, rel=1e-6)
    assert h["slope"] == pytest.approx(0.8851970197209847, rel=1e-9) and h["slope_ok"]
    s = plan.h_slope(xs, ys, -1, n_boot=2000)
    assert s["slope"] == pytest.approx(-5.6953551797633875, rel=1e-9) and s["pass_"] and s["p"] == pytest.approx(1 / 2001)
    assert not plan.h_slope(xs, ys, 1, n_boot=2000)["pass_"]
    assert plan.h9_sign(9, 12)["p"] == pytest.approx(0.072998046875)
    r = plan.ratio_error([1, 2], [3, 5], 2., 1.)
    assert (r["ratio"], r["gap"], r["pred"], r["gap_pred"]) == (2.75, 1.75, 2.0, 1.0)
    f = plan.family(dict(a=0.01, b=0.04, c=0.03))
    assert [f[k]["reject"] for k in "abc"] == [True, False, False]
    assert f["a"]["p_holm"] == pytest.approx(0.03)
    c = plan.coverage([0, 0, 0], [1, 1, 1], [0.5, 2, 0.1])
    assert c["covered"] == 2 and c["tightness_median"] == 2.0


def test_p_in_unit_interval():
    P, B, *_ = _data()
    assert 0 < plan.h_bayes_margin(P, B, 0.01, n_boot=500)["p"] <= 1
