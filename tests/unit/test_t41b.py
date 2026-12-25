import numpy as np
from fiveax.theory import t41b


def test_closed_forms_match_monte_carlo():
    r = np.random.default_rng(0); a = 3.0 * np.array([0.5, 0.3, 0.15, 0.05]); N = 5; n = 400_000
    P = r.dirichlet(a, n)
    H = -(P * np.log(P)).sum(1).mean()
    L = np.log(P); kap = ((L - L.mean(1, keepdims=True)) ** 2).sum(1).mean()
    cnt = np.stack([r.multinomial(N, p) for p in P[:60_000]]); y = np.array([r.choice(4, p=p) for p in P[:60_000]])
    ce = -np.log((cnt[np.arange(len(y)), y] + a[y]) / (N + a.sum())).mean()
    assert abs(t41b.expected_entropy(a) - H) < 3e-3
    assert abs(t41b.kappa(a) - kap) / kap < 1e-2
    assert abs(t41b.bayes_loss(a, N) - ce) < 1.5e-2
    assert t41b.bayes_loss(a, N) >= t41b.expected_entropy(a)


def test_threshold_is_where_the_gap_changes_sign():
    a = 4.0 * np.full(8, 1 / 8); th = t41b.threshold(a, 10, 1e-3)
    gap = lambda M: 1e-3 / 2 * (M * th["kappa"] - th["c"]) - th["Delta"]
    assert gap(th["Mstar"]) <= 0 < gap(th["Mstar"] + 1)
