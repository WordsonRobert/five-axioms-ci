import numpy as np
import torch
from fiveax.explain import mech, mech_ln
from fiveax.models.attn_only import Transformer


def _forced(m, x):
    """Direct forward of the torch modules with layer-1 attention forced to prev(i) and layer 2 exact."""
    md = m.double(); xb = torch.as_tensor(x); T = xb.shape[1]
    with torch.no_grad():
        h = md.tok(xb) + md.pos(torch.arange(T)); b0, b1 = md.blocks
        u = b0.ln1(h); d = h.shape[-1]; v = u @ b0.qkv.weight[2 * d:].T
        pj = torch.tensor([max(i - 1, 0) for i in range(T)]); h = h + b0.o(v[:, pj])
        h = b1(h); return md.head(md.ln(h)).numpy()


def test_tables_match_forced_forward():
    torch.manual_seed(1); m = Transformer(5, d=16, layers=2, heads=1, max_len=12, init_scale=0.3); m.eval()
    x = np.random.default_rng(0).integers(0, 5, (32, 12)); R = mech_ln.readoff(m, 12); w = mech_ln.weights(m)
    assert np.abs(mech_ln.mech_logits(w, R, x, scores="exact") - _forced(m, x)).max() < 1e-9
    net, A, _ = mech_ln.net_forward(m, x); assert A[0].shape == (32, 12, 12)
    with torch.no_grad():
        assert np.abs(net - m.double()(torch.as_tensor(x)).numpy()).max() < 1e-12


def test_query_marginals_and_regime():
    torch.manual_seed(2); m = Transformer(4, d=8, layers=2, heads=1, max_len=6, init_scale=0.3); m.eval(); R = mech_ln.readoff(m, 6)
    assert np.allclose(R.q_tok.mean(0), 0) and np.allclose(R.q_tok[:, None] + R.q_pos[None], R.Q2.mean(0), atol=np.abs(R.Q2).max())
    x = np.array([[0, 1, 0, 1, 0, 2]]); assert mech_ln.regime(x).tolist() == [[0, 0, 1, 1, 2, 0]]
    M = mech_ln.mech_logits(mech_ln.weights(m), R, x); assert M.shape == (1, 6, 4) and np.isfinite(mech.eps(M, M)).all()
