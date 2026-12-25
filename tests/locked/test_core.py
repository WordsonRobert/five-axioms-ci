import dataclasses
import numpy as np, pandas as pd, pytest, torch
from scipy.special import softmax
from fiveax import stats
from fiveax.data import bayes, universe as U
from fiveax.models.attn_only import Transformer
from fiveax.theory import certificates as C, plateau_solver as S, timing
from fiveax.train import trainer as T

CFG = U.UniverseConfig(K=4, T=24, n_docs=64)


# ---- E1
def test_document_independent_of_corpus_size():
    a, _ = U.corpus(CFG); b, _ = U.corpus(dataclasses.replace(CFG, n_docs=10)); assert (a[:10] == b).all()
    assert not (a[:10] == U.corpus(CFG, 10, stream=3)[0]).all()


def test_facts_are_consistent_and_zipf():
    c = dataclasses.replace(CFG, n_keys=6, fact_prob=1.0, n_docs=1500, zipf_s=1.2); f = U.fact_table(c); n = np.zeros(6)
    for d in range(c.n_docs):
        x = U.document(c, d); n[x.key] += 1; assert x.tokens[x.pos] == c.K + x.key and x.tokens[x.pos + 1] == f[x.key]
    assert np.abs(n / n.sum() - U.zipf_pmf(c)).max() < .05


def test_pstar_equals_posterior_predictive():
    """Importance-weighted posterior predictive from the generative model, to 1e-3 (E1 acceptance)."""
    K, a, Q = 3, 4.0, U.global_table(U.UniverseConfig(K=3)); x = np.array([[0, 1, 0, 2, 0, 1, 1, 0]])
    P = np.random.default_rng(0).dirichlet(a * Q[0], size=4_000_000); N = bayes.counts(x, K)[0, -1]
    w = np.prod(P ** N, axis=1); assert np.abs((w[:, None] * P).sum(0) / w.sum() - bayes.pstar(x, Q, a)[0, -1]).max() < 1e-3


# ---- E2/E3
def test_model_params_and_causality():
    V, d = 10, 32; m = Transformer(V, d, 2, 2, 16); assert sum(p.numel() for p in m.parameters()) == V * d * 2 + 16 * d + 2 * (4 * d * d + 2 * d) + 2 * d
    x = torch.randint(V, (2, 16)); y = x.clone(); y[:, 9:] = (y[:, 9:] + 1) % V; assert torch.equal(m(x)[:, :9], m(y)[:, :9])
    with torch.device("meta"):
        assert 7e6 < sum(p.numel() for p in Transformer(256, 448, 4, 8, 256, True).parameters()) < 1.2e7


def test_crn_deletion():
    X, _ = U.corpus(CFG); c = T.TrainConfig(steps=20, batch=2, d=16); h = lambda **k: T.param_hash(T.train(c, X, 4, **k).model)
    base = h(); drawn = set(T.schedule(c, 64).ravel()); unseen = next(i for i in range(64) if i not in drawn)
    assert base == h() == h(delete=[]) == h(delete=[unseen]) and h(delete=[next(iter(drawn))]) != base
    assert T.param_hash(T.train(dataclasses.replace(c, seed=1), X, 4).model) != base


# ---- E4 and the proved bounds
@pytest.fixture(scope="module")
def prob():
    r = np.random.default_rng(0); return r.normal(size=(50, 4)), np.eye(3)[r.integers(3, size=50)]


def test_solver_closed_form():
    """One bias feature, no confusion with lam->0: softmax(W) must equal the class frequencies."""
    Y = np.eye(3)[[0] * 5 + [1] * 3 + [2] * 2]; s = S.solve(np.ones((10, 1)), Y, 1e-7); assert np.allclose(softmax(s.W[:, 0]), [.5, .3, .2], atol=1e-5)
    with pytest.raises(ValueError): S.solve(np.ones((10, 1)), Y, 0)


def test_solver_unique_and_moment_condition(prob):
    P, Y = prob; a = S.solve(P, Y, .1); b = S.solve(P, Y, .1, W0=np.random.default_rng(1).normal(size=(3, 4)) * 5)
    assert np.linalg.norm(a.W - b.W) <= a.cert + b.cert
    assert np.allclose(((softmax(P @ a.W.T, axis=1) - Y) / 50).T @ P, -.1 * a.W, atol=1e-8)


@pytest.mark.parametrize("lam", [.01, .1, 1.])
@pytest.mark.parametrize("m", [1, 7])
def test_removal_bounds_and_convention_mismatch(prob, lam, m):
    P, Y = prob; W = S.solve(P, Y, lam).W; d = np.arange(m); k = np.arange(m, 50); w = np.full(50, 1 / 50); w[d] = 0
    dm = np.linalg.norm(W - S.solve(P, Y, lam, w).W); dr = np.linalg.norm(W - S.solve(P[k], Y[k], lam).W)
    assert dm <= C.removal_masked(W, P, Y, d, lam) + 1e-6 and dr <= C.removal_mean(W, P, Y, d, lam) + 1e-6


def test_loo_ridge():
    r = np.random.default_rng(2); X, y, d, k = r.normal(size=(30, 5)), r.normal(size=30), np.arange(4), np.arange(4, 30)
    assert np.allclose(C.loo_ridge(X, y, d, .7), np.linalg.solve(X[k].T @ X[k] + .7 * np.eye(5), X[k].T @ y[k]))


def test_t15_probability_feature_fails_log_feature_works():
    p = np.array([.1, .25, .5, .8]); Y = np.stack([p, 1 - p], 1); fit = lambda F: np.abs(softmax(F @ S.solve(F, Y, 1e-7, gtol=1e-9).W.T, axis=1) - Y).max()
    assert fit(np.c_[np.ones(4), Y]) > 1e-3 and fit(np.log(Y)) < 1e-4


# ---- E5
def test_timing_against_ode():
    from scipy.integrate import solve_ivp
    g, e, s, th = 1.3, .4, 1e-3, 1.; ev = lambda t, x: x[0] - th; ev.terminal = True
    for sign in (-1, 0, 1):
        t = solve_ivp(lambda t, x: g * x + sign * e * x ** 2, (0, 50), [s], events=ev, rtol=1e-10, atol=1e-12).t_events[0][0]
        lo, hi = timing.perturbed_interval(th, s, g, e); assert lo <= t <= hi
        if not sign: assert t == pytest.approx(timing.linear_escape(th, s, g), rel=1e-6)
    assert timing.ratios([2., 1.]) == [1., 2.]


# ---- statistics
def test_js():
    p, q = np.array([1., 0]), np.array([0., 1]); assert stats.js(p, q) == pytest.approx(np.log(2)) and stats.js(p, p) == 0
    a, b = np.random.default_rng(0).dirichlet(np.ones(5), 2); assert stats.js(a, b) == pytest.approx(stats.js(b, a))


def test_tost_type_one_error():
    r = np.random.default_rng(1); k = sum(stats.tost_paired(r.normal(.5, 1, 40), np.zeros(40), .5) < .05 for _ in range(1000))
    lo, hi = stats.clopper_pearson(k, 1000, .001); assert lo <= .05 <= hi
    with pytest.raises(ValueError): stats.tost_paired([1, 2], [1, 2], 0)


def test_golden():
    assert stats.clopper_pearson(6000, 6000)[0] == pytest.approx(.025 ** (1 / 6000)) and stats.clopper_pearson(6000, 6000)[0] > .9993
    assert np.allclose(stats.holm([.01, .04, .03])[1], [.03, .06, .06]) and stats.auroc([0, 0, 1, 1], [.1, .4, .35, .8]) == .75


def test_energy():
    r = np.random.default_rng(0); a = r.normal(size=(50, 2))
    assert stats.energy_pvalue(a, r.normal(1.5, 1, (50, 2)), 199) <= .01 and stats.energy_pvalue(a, r.normal(size=(50, 2)), 199) > .05


def test_bootstrap_coverage_with_seed_effect():
    r = np.random.default_rng(3); hit = 0
    for t in range(100):
        a = r.normal(size=(20, 1, 1)) + r.normal(size=(20, 5, 6)); _, lo, hi = stats.hierarchical_bootstrap(a, 200, seed=t); hit += lo <= 0 <= hi
    assert hit >= 86
    x = np.abs(r.normal(size=(6, 5, 6))) + 1; e, lo, hi = stats.hierarchical_bootstrap(2 * x, 200, denom=x); assert e == pytest.approx(2) and lo < 2 < hi


def test_mixed():
    r = np.random.default_rng(0); df = pd.DataFrame([(c, s, d) for c in range(2) for s in range(6) for d in range(8)], columns=["condition", "seed", "doc"])
    df["js"] = df.condition * 1. + r.normal(0, .3, 6)[df.seed] + r.normal(0, .3, 8)[df.doc] + r.normal(0, .1, len(df))
    assert stats.mixed_js(df).params["C(condition)[T.1]"] == pytest.approx(1, abs=.1)


def test_systematic_error_identity_and_unbiasedness():
    r = np.random.default_rng(5); P, t = r.dirichlet(np.ones(4), (6, 3)), r.dirichlet(np.ones(4), 3); H = stats.hellinger2
    direct = H(P, t[None]).mean(0) - np.mean([H(P[i], P[j]) for i in range(6) for j in range(6) if i != j], 0) / 2
    assert np.allclose(stats.systematic(P, t), direct) and np.allclose(H(P, P), 0)
    big = r.dirichlet([9, 5, 3, 1], 200_000); true = ((np.sqrt(big).mean(0) - np.sqrt(t[0])) ** 2).sum() / 2
    est = stats.systematic(big.reshape(5, -1, 4), t[0]); assert abs(est.mean() - true) < 4 * est.std() / len(est[0] if est.ndim > 1 else est) ** .5
    _, lo, hi = stats.systematic_ci(r.dirichlet([9, 5, 3, 1], (5, 40, 7)), t[0]); assert lo < true < hi
