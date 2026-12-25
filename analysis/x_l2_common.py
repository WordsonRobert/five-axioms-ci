"""A10 (explain/PREREG_L2.md) shared code: seed loading, a numpy float64 forward with swap hooks, and M's components."""
import json
from dataclasses import dataclass
from pathlib import Path
import numpy as np, torch, yaml
from fiveax.data import universe
from fiveax.explain import mech, mech_ln
from fiveax.models.attn_only import Transformer

ROOT = Path(__file__).resolve().parents[1]; XR = ROOT / "results/explain"


@dataclass
class Ctx:
    seed: int; m: Transformer; u: universe.UniverseConfig; T: int; K: int; w: mech_ln.W; R: mech_ln.Readoff; lam: np.ndarray; late: list; clean: np.ndarray


def load(seed: int) -> Ctx:
    dd = ROOT / f"explain/checkpoints/a0-s{seed}"; c = yaml.safe_load(open(dd / "config.yaml")); u = universe.UniverseConfig(**c["universe"])
    m = Transformer(u.vocab, d=64, layers=2, heads=1, max_len=u.T); m.load_state_dict(torch.load(dd / "final.pt")); m.eval(); T = u.T - 1
    lam = np.array(json.load(open(XR / f"a8-cert{'' if seed == 0 else f'-s{seed}'}.json"))["lam"])
    lam = np.minimum(np.ceil(lam * 2 ** 30 + 2 ** 30 * 1e-6) / 2 ** 30, 1.0)       # JSON keeps 6 decimals: round up (sound)
    late = json.load(open(XR / f"e5-a0-s{seed}.json"))["late_positions"]; clean = ~np.isin(np.arange(T), late)
    return Ctx(seed, m, u, T, u.K, mech_ln.weights(m), mech_ln.readoff(m, T), lam, late, clean)


def lnz(x, g, b, eps=1e-5):
    mu = x.mean(-1, keepdims=True); v = ((x - mu) ** 2).mean(-1, keepdims=True); s = np.sqrt(v + eps)
    return (x - mu) / s * g + b, s[..., 0]


def softmax_causal(s):
    T = s.shape[-1]; s = np.where(np.tril(np.ones((T, T), bool)), s, -np.inf)
    a = np.exp(s - s.max(-1, keepdims=True)); return a / a.sum(-1, keepdims=True)


def prev_onehot(n, T):
    a = np.zeros((n, T, T)); a[:, 0, 0] = 1; a[:, np.arange(1, T), np.arange(T - 1)] = 1; return a


def fwd(C: Ctx, x, clamp1=False, attn2=None, freeze2=None, freezef=None):
    """Network forward. clamp1: layer-1 attention = exact previous token. attn2: replace layer-2 attention.
    freeze2/freezef: replace the LN2 / LN_f scale sigma by the given [T] array."""
    w = C.w; n, T = x.shape
    h0 = w.E[x] + w.P[:T][None]
    u1, _ = lnz(h0, *w.ln[0]); a1 = prev_onehot(n, T) if clamp1 else softmax_causal((u1 @ w.Wq[0]) @ (u1 @ w.Wk[0]).transpose(0, 2, 1) / 8)
    h1 = h0 + (a1 @ (u1 @ w.Wv[0])) @ w.Wo[0]
    u2, s2 = lnz(h1, *w.ln[1])
    if freeze2 is not None:
        u2 = (h1 - h1.mean(-1, keepdims=True)) / freeze2[None, :, None] * w.ln[1][0] + w.ln[1][1]
    a2 = softmax_causal((u2 @ w.Wq[1]) @ (u2 @ w.Wk[1]).transpose(0, 2, 1) / 8) if attn2 is None else attn2
    V2 = u2 @ (w.Wv[1] @ w.Wo[1]); h2 = h1 + a2 @ V2
    uf, sf = lnz(h2, *w.ln[2])
    if freezef is not None:
        uf = (h2 - h2.mean(-1, keepdims=True)) / freezef[None, :, None] * w.ln[2][0] + w.ln[2][1]
    return dict(h1=h1, a1=a1, a2=a2, V2=V2, h2=h2, s2=s2, sf=sf, logits=uf @ w.U)


def mparts(C: Ctx, x):
    """M's layer-1 residual atoms, value atoms, attention, and logits."""
    pv, cur, jj = mech_ln._idx(x); R = C.R
    aM = softmax_causal(mech_ln.scores_M(R, x)); R1 = R.R1[pv, cur, jj]; Vt = R.Vt[pv, cur, jj]
    return dict(R1=R1, Vt=Vt, aM=aM, logits=lnz(R1 + aM @ Vt, *C.w.ln[2])[0] @ C.w.U)


def readout(C: Ctx, h1, V, a):
    return lnz(h1 + a @ V, *C.w.ln[2])[0] @ C.w.U


def batched(f, x, bs=512):
    outs = [f(x[s:s + bs]) for s in range(0, len(x), bs)]
    return {k: np.concatenate([o[k] for o in outs]) for k in outs[0]} if isinstance(outs[0], dict) else np.concatenate(outs)


def matched(x):
    """mt[n, i, j] = (j >= 1, j <= i, x_{j-1} = x_i)."""
    n, T = x.shape; pv = np.concatenate([x[:, :1], x[:, :-1]], 1); mt = pv[:, None, :] == x[:, :, None]; mt[:, :, 0] = False
    return mt & np.tril(np.ones((T, T), bool))[None]


eps = mech.eps
