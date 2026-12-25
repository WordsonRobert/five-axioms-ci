"""Read-off checks: p(i,j) equals the brute-force uniform-token expectation of the mechanistic layer-2 score minus beta*E[match]."""
import itertools
import numpy as np
import torch
from fiveax.explain import mech
from fiveax.models.explain_net import ExplainNet


def test_p_bruteforce():
    torch.manual_seed(1); K, T = 3, 4; m = ExplainNet(K, 6, 2, T, init_scale=0.5)
    R = mech.readoff(m); w = mech.weights(m); E, P = w["E"], w["P"]
    OV1 = w["Wv"][0] @ w["Wo"][0]; G = w["Wq"][1] @ w["Wk"][1].T / np.sqrt(w["d"])
    tot = np.zeros((T, T)); seqs = list(itertools.product(range(K), repeat=T))
    for x in seqs:
        h0 = E[list(x)] + P; h1 = np.stack([h0[j] + h0[max(j - 1, 0)] @ OV1 for j in range(T)])
        tot += h1 @ G @ h1.T
    tot /= len(seqs)
    for i in range(T):
        for j in range(i + 1):
            assert abs(R.p[i, j] - (tot[i, j] - (R.beta / K if j >= 1 else 0))) < 1e-10


def test_mech_shapes_and_minimal():
    torch.manual_seed(2); m = ExplainNet(4, 8, 2, 16, init_scale=0.3); R = mech.readoff(m)
    x = np.random.default_rng(0).integers(0, 4, (5, 16))
    for kw in ({}, {"beta": np.inf}, {"flat_p": True}, {"minimal": True}):
        L = mech.mech_logits(R, x, **kw); assert L.shape == (5, 16, 4) and np.isfinite(L).all()
    assert mech.eps(mech.net_logits(m, x), mech.net_logits(m, x)).max() == 0
