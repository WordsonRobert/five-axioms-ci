# netLogits: Lean ↔ PyTorch, side by side (for the FC-A4 registration review)

- **PyTorch model:** `fiveax/models/attn_only.py`. A0 is loaded as `Transformer(u.vocab, d=64, layers=2, heads=1, max_len=u.T)` (`analysis/x_l2_common.py:20`): K = 8 tokens, d = 64, one head, `mlp=False`, inputs of length T = 63. `load_state_dict` is strict, so the checkpoint has no MLP weights.
- **Lean:** `lean/FiveAxioms/ExplainDefs.lean` (layer 1, `L1W`), `L2BDefs.lean` (`L2W`), `FCDefs.lean` (`L3W`, `netLogits`). Row-vector convention: `vm v M = v M`.
- **Weight binding:** `fiveax/explain/mech_ln.weights`, with every tensor cast `float32 → float64` exactly (`f(t) = t.detach().double()`).
  - PyTorch `Linear` computes `x Wᵀ`, so the exporter stores `Wq = qkv.weight[:d].T`, `Wk = qkv.weight[d:2d].T`, `Wv = qkv.weight[2d:].T`, `Wo = o.weight.T`, `U = head.weight.T`.
  - Lean then uses `v M` with these matrices.

| step | PyTorch (`attn_only.py`) | Lean | match |
|---|---|---|---|
| token + position embedding | `h = tok(x) + pos(arange(T))` | `L2W.e0 θ t k e = E t e + P k e` | ✓ (P: first T = 63 rows of `pos.weight`) |
| LN eps | `nn.LayerNorm(d)`: eps = 1e-5 (default) | `lnEps = 1/100000` | ✓ (Lean is the exact real; PyTorch stores eps in float32) |
| LN normalisation | `(x − mean) / sqrt(var_biased + eps)` | `ln0 eps x i = cent x i / sig eps x`, `sig = sqrt(‖cent x‖²/n + eps)` | ✓ (biased variance in both) |
| LN affine | `weight ⊙ · + bias` (ln1 of each block, final ln) | `L1W.u`: `g ⊙ ln0 + b`; `L2W.ell`: `g2 ⊙ ln0 + b2`; `L3W.ellf`: `gf ⊙ ln0 + bf` | ✓ |
| q, k, v projections | `qkv = Linear(d, 3d, bias=False)`, split q, k, v | `Wq/Wk` (layer 1, `L1W`), `Wv/Wo` (`L2W`), `Wq2/Wk2` (`L2W`), `Wv2/Wo2` (`L3W`); **no bias terms** | ✓ **no biases** (`bias=False` in qkv, o and head) |
| heads | `heads=1`: one head of width d = 64 | single head, width d | ✓ |
| score scaling | `q @ kᵀ / q.shape[-1] ** 0.5` = `/ √64` | layer 1: `L1W.score … / Real.sqrt d`; layer 2: `L2W.bil … / Real.sqrt d` (`snet`) | ✓ (`head_dim = d` since one head) |
| causal mask | `masked_fill(triu(1), −inf)` (keys j > i removed) | `L1W.attn`, `csm`: `if j ≤ i then exp/∑_{j' ≤ i} exp else 0` | ✓ |
| softmax | `.softmax(-1)` over keys | `exp(s_ij) / ∑_{j' ≤ i} exp(s_ij')` | ✓ (shift-invariant; PyTorch's max-subtraction does not change the value) |
| attention output | `o((a @ v))`: mix values, then `Wo` | layer 1: `∑_k attn · v1`, `v1 = u Wv Wo`; layer 2: `∑_j attn2 · val2(ell h1_j)`, `val2 u = u Wv2 Wo2` | ✓ (linear, so mixing before or after `Wo` is equal) |
| residual adds | `x = x + o(...)` in each block, no MLP | `h1 = e0 + ∑ attn·v1` (`L2W.h1`); `h2 = h1 + ∑ attn2·val2` (`L3W.h2`) | ✓ |
| final LN | `self.ln(h)` | `L3W.ellf (h2 c i)` | ✓ |
| unembedding | `head = Linear(d, vocab, bias=False)` | `L3W.unemb u y = ∑_e u e · U e y` | ✓ (no bias) |
| output | logits at every position | `netLogits θ c i : Fin K → ℝ` at position i | ✓ |

**Numerical cross-check (seeds 0 and 1, 32 diagnostic contexts each, all 63 positions):** `max |PyTorch float64 logits − x_l2_common.fwd logits|` is 3.1e-15 and 3.6e-15, against a maximum |logit| of 3.12 and 3.27. `fwd` is the numpy mirror of the Lean definitions above.

**Semantics:** the Lean objects are exact real arithmetic on the exported dyadic weights. PyTorch runs in float32 at training time. The theorems are about the exact-real network with the exported weights, which is the object the A8 / L2-B theorems already use.

## The two confirmations requested for FC-A4
- **(a) Biases.** The PyTorch attention projections have no biases (`nn.Linear(d, 3d, bias=False)`, `nn.Linear(d, d, bias=False)`), and neither does the unembedding (`nn.Linear(d, vocab, bias=False)`). The only biases are the LayerNorm affine biases (`b`, `b2`, `bf`), which Lean includes.
- **(b) 1/√d scaling.**
  - The network's layer-2 score `snet = bil(ell h1_i, ell h1_j)` divides by `√d` once, inside `bil`.
  - The mechanisms place the same single `1/√d` on the query side: `Q2 = ell(R1) Wq2 / √d`. `q_tok` and `q_pos` are means of `Q2`, and `qM2` is built from `Q2`, `q_tok` and `q_pos`.
  - The scores `sM` and `sM2` are dot products of that query with `ell(·) Wk2`, with no further scaling. `(u Wq2/√d)·(w Wk2) = (u Wq2)·(w Wk2)/√d`, so the scaling is identical.
