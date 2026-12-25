"""FC3: structural checks on the frozen FC-DEF-E evaluator (fiveax/fc/dsl.py)."""
import ast
import pathlib
import numpy as np
from fiveax.fc import dsl, iv
from fiveax.fc.iv import I

SRC = pathlib.Path(dsl.__file__).read_text()


def test_ops_cap_every_position() -> None:
    T = 63
    for i in range(T):
        assert dsl.ops_pair(i)["total"] <= 64 * T * T


def test_no_length64_contraction() -> None:
    """dsl.py never multiplies by a weight matrix (no matmul / @), so it has no length-64 operation of its own."""
    tree = ast.parse(SRC)
    for node in ast.walk(tree):
        assert not (isinstance(node, ast.BinOp) and isinstance(node.op, ast.MatMult))
        if isinstance(node, ast.Attribute):
            assert node.attr != "matmul"


def test_tab_encloses_point() -> None:
    t = dict(p=np.array([0.1, -2.0]), r=1e-12); x = dsl.tab(t, slice(None))
    assert isinstance(x, I) and (x.lo <= t["p"]).all() and (x.hi >= t["p"]).all()
    assert (x.hi - x.lo >= 2e-12).all()


def test_h1proj_shapes() -> None:
    K, T, R = 3, 5, 4; rng = np.random.default_rng(0)
    tb = {"H_f": dict(p=rng.normal(size=(K, T, R)), r=0.0), "V_f": dict(p=rng.normal(size=(K, T, R)), r=0.0)}
    x = rng.integers(0, K, size=(2, T)); jj = np.broadcast_to(np.arange(T), x.shape)
    a = np.tril(rng.random((2, T, T))); a /= a.sum(-1, keepdims=True)
    out = dsl.h1proj(tb, "f", x, jj, iv.pt(a))
    ref = tb["H_f"]["p"][x, jj] + np.einsum("njk,nkr->njr", a, tb["V_f"]["p"][x, jj])
    assert (out.lo <= ref + 1e-12).all() and (out.hi >= ref - 1e-12).all()
