import numpy as np
import torch
from fiveax.explain import export
from fiveax.models.explain_net import ExplainNet


def test_dyadic_exact_and_round_trip(tmp_path):
    for x in (0.0, 1.0, -0.375, 1e-8, 3.1415927, -2.5e-30):
        m, e = export.dyadic(x); assert m / 2 ** e == float(np.float32(x)) and e >= 0
    torch.manual_seed(0); net = ExplainNet(4, 16, 2, 32, init_scale=0.3)
    p = tmp_path / "w.json"; h = export.export(net, p, {"name": "test"})
    assert len(h) == 64 and (tmp_path / "w.sha256").read_text().startswith(h)
    x = np.random.default_rng(0).integers(0, 4, (64, 32))
    assert export.round_trip(net, p, x) < 1e-5
