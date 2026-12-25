"""ExplainNet matches the pre-registered formulas (explain/EXPLAIN_PREREG.md §1) computed independently in numpy, has no LayerNorm, is causal."""
import numpy as np
import torch
from fiveax.models.explain_net import ExplainNet


def np_forward(m, x):
    E, P, U = (t.detach().double().numpy() for t in (m.E, m.P, m.U))
    h = E[x] + P[: len(x)]; T = len(x)
    for l in range(m.nl):
        Wq, Wk, Wv, Wo = (w[l].detach().double().numpy() for w in (m.Wq, m.Wk, m.Wv, m.Wo))
        s = (h @ Wq) @ (h @ Wk).T / np.sqrt(m.d)
        s[np.triu_indices(T, 1)] = -np.inf
        a = np.exp(s - s.max(1, keepdims=True)); a /= a.sum(1, keepdims=True)
        h = h + a @ (h @ Wv @ Wo)
    return h @ U


def test_matches_numpy_and_causal():
    torch.manual_seed(0); m = ExplainNet(4, 16, 2, 32, init_scale=0.3).double()
    x = np.random.default_rng(0).integers(0, 4, 32)
    out = m(torch.tensor(x)[None])[0].detach().numpy()
    assert np.allclose(out, np_forward(m, x), atol=1e-10)
    x2 = x.copy(); x2[20] = (x2[20] + 1) % 4
    out2 = m(torch.tensor(x2)[None])[0].detach().numpy()
    assert np.allclose(out[:20], out2[:20], atol=1e-12) and not np.allclose(out[20:], out2[20:])
    assert not any(isinstance(mod, torch.nn.LayerNorm) for mod in m.modules())
    assert sum(p.numel() for p in m.parameters()) == 4 * 16 + 32 * 16 + 16 * 4 + 2 * 4 * 16 * 16
