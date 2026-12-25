"""E3: export ExplainNet float32 weights as exact dyadics m * 2^-e (m: int, e: nat). float32 values are exactly dyadic, so this is the checkpoint
itself. Writes explain/weights/<name>.json (+ .sha256). Round trip: a float64 forward pass on the decoded dyadics equals the float32 network within 1e-5."""
from __future__ import annotations
import hashlib, json
from fractions import Fraction
from pathlib import Path
from typing import Any
import numpy as np
import torch
from fiveax.models.explain_net import ExplainNet


def dyadic(x: float) -> tuple[int, int]:
    """Exact (m, e) with x = m / 2^e and e >= 0 minimal."""
    f = Fraction(float(np.float32(x)))
    m, d = f.numerator, f.denominator
    e = d.bit_length() - 1
    assert d == 1 << e, "float32 is dyadic"
    return m, e


def tensors(m: ExplainNet) -> dict[str, np.ndarray[Any, Any]]:
    out = {"E": m.E, "P": m.P, "U": m.U}
    for l in range(m.nl):
        for k, W in (("Wq", m.Wq), ("Wk", m.Wk), ("Wv", m.Wv), ("Wo", m.Wo)):
            out[f"{k}{l}"] = W[l]
    return {k: v.detach().float().numpy() for k, v in out.items()}


def export(m: ExplainNet, path: Path, meta: dict[str, Any]) -> str:
    data: dict[str, Any] = {"meta": meta | {"d": m.d, "layers": m.nl, "format": "dyadic m*2^-e, row-major"}, "tensors": {}}
    for k, a in tensors(m).items():
        data["tensors"][k] = {"shape": list(a.shape), "m": [], "e": []}
        for x in a.ravel():
            mm, ee = dyadic(float(x)); data["tensors"][k]["m"].append(mm); data["tensors"][k]["e"].append(ee)
    txt = json.dumps(data, separators=(",", ":"), sort_keys=True)
    path.parent.mkdir(parents=True, exist_ok=True); path.write_text(txt)
    h = hashlib.sha256(txt.encode()).hexdigest(); path.with_suffix(".sha256").write_text(f"{h}  {path.name}\n")
    return h


def load_dyadic(path: Path) -> dict[str, np.ndarray[Any, Any]]:
    data = json.loads(path.read_text())
    return {k: (np.array(t["m"], dtype=np.float64) / np.exp2(np.array(t["e"], dtype=np.float64))).reshape(t["shape"]) for k, t in data["tensors"].items()}


def forward64(W: dict[str, np.ndarray[Any, Any]], x: np.ndarray[Any, Any], layers: int) -> np.ndarray[Any, Any]:
    d = W["E"].shape[1]; T = x.shape[1]; h = W["E"][x] + W["P"][None, :T]; causal = np.tril(np.ones((T, T), bool))
    for l in range(layers):
        s = np.einsum("nid,de,nje->nij", h @ W[f"Wq{l}"], np.eye(d), h @ W[f"Wk{l}"]) / np.sqrt(d)
        s = np.where(causal, s, -np.inf); a = np.exp(s - s.max(-1, keepdims=True)); a /= a.sum(-1, keepdims=True)
        h = h + a @ (h @ W[f"Wv{l}"] @ W[f"Wo{l}"])
    return h @ W["U"]


def round_trip(m: ExplainNet, path: Path, x: np.ndarray[Any, Any]) -> float:
    with torch.no_grad():
        net32 = m.float()(torch.as_tensor(x)).numpy()
    return float(np.abs(forward64(load_dyadic(path), x, m.nl) - net32).max())
