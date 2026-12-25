# Review sheet: FC-T5 for the DECISION rung M′₂ (AMENDMENT-REQUEST FC-A4)

For the author, before any registration (X-REG / Comparator). Nothing on this sheet is registered yet.

## 1. What is being proposed
- **The statement:** FC-T1 says the network's logits are within `E(c, i)` of a mechanism's logits for every context. FC_PREREG §2 already pre-declared FC-T5: FC-T1 with M replaced by the DECISION rung.
- **The mechanism:** the DECISION rung is M′₂, frozen at FC3 and amended by FC-A3.
- **The Lean shape (new):**
  ```lean
  def FC5Stmt (θ : L3W K T d) (V : Fin d → Fin r → ℚ) (E : (Fin T → Fin K) → Fin T → ℚ) (imax : ℕ) : Prop :=
    ∀ c i, 1 ≤ i.val → i.val ≤ imax → ∀ y, |cgap (θ.netLogits c i) (θ.mech2Logits V c i) y| ≤ (E c i : ℝ)
  def FC5MarginStmt θ V E imax : Prop :=   -- M′₂ margin > 2E ⇒ same strict argmax for the network
  ```
- **The instance to be proved per seed (FC6/FC7):**
  - `FC5Stmt θ_s V_s E_s I*`, with `r = 16`;
  - `θ_s` the exported A0 weights;
  - `V_s` the stored 64 × 16 projection;
  - `E_s` the Lean rational evaluator of `fiveax/fc/dsl.py`;
  - `I*` = 56 if `a0_l2b_56` is CI-checked before look 1, else 30 (FC_PREREG §1).

## 2. M′₂, line by line (lean/FiveAxioms/FCDefs.lean; every object except V is computed from the weights)
| object | Lean | Python twin |
|---|---|---|
| layer 1 | `L2W.h1` (the network's exact layer 1, A8-certified separately) | `mech_iv`: `h1` |
| read-off query | `L2W.qtok (c i) + L2W.qpos i` (means of `Q2`) | `Tables.qiv` |
| rank-16 correction | `∑_k ((Q2 − qtok − qpos) · V_k) V_k` at the atom `(c (prv i), c i, i)` | `Tables.Eriv` |
| score | `sM2 = qM2 · (LN2(h1_j) Wk2)` (exact keys) | `sm` |
| attention | `csm (sM2 V c)` (causal softmax) | `am` |
| residual | `h1_i + ∑_j attn_ij · LN2(h1_j) Wv2 Wo2` (exact values) | `y` |
| logits | `unemb (ellf (hM2 …))` | `m` (centred, bias term removed) |

## 3. What the author should check
1. **Scope of the claim.** It is about M′₂, not M. M′₂ keeps the network's layer 1, keys and values. The explanation is that:
   - the layer-2 query is the read-off query plus a rank-16 correction;
   - E certifies the residual gap for every context.
2. **Rank 16 is a threshold, not a free parameter.** Coverage on stream 8 at ε = 0.5 (`results/explain/fc3-rank-pareto.json`, descriptive):

   | rank | M′₂ size (bits, s0) | coverage, I* = 56, s0 / s1 | coverage, I* = 30, s0 / s1 |
   |---|---|---|---|
   | 4 | 1,979,696 | 0.0000 / 0.0003 | 0.0000 / 0.0006 |
   | 8 | 2,007,293 | 0.0040 / 0.0157 | 0.0075 / 0.0289 |
   | 16 | 2,062,495 | 0.8916 / 0.8962 | 0.9636 / 0.9318 |

   At ranks 4 and 8 the actual error is larger (median 0.054 and 0.028 vs 0.008, s0 dev, 500 documents). E is much looser still, because the dropped query tail enters the score box at full key norm. Ranks 4 and 8 are not rungs and are not tested.
3. **Size framing** (`results/explain/fc3-cost.json`), three numbers kept separate:

   | | s0 | s1 |
   |---|---|---|
   | mechanism M′₂ (weights + rule + 64 × 16 projection) | 2,064,815 bits = 1,952,060 + 2,320 + 110,435 | 2,058,407 bits |
   | certificate (E's tables + scalars) | 173,959 rationals, 18.46 Mbit | 18.44 Mbit |
   | proof cost vs brute force (FC-T5, ∀ contexts) | I* = 56: 10^8.4 vs 10^58.3 ops (ratio 10^50.0); I* = 30: ratio 10^26.5 | same |

   - The mechanism is 5.8% larger than the weights it reuses. It is not a compression of the weights. Its content is structural: the low-rank query and its read-off.
   - The compression claim belongs to the certificate against brute force.
4. **No DECISION stream touched.** All numbers come from stream 8, seeds 0 and 1.
5. **Not changed:**
   - (c)'s factor 2 in `rho2` stays as frozen. It is sound and slightly loose.
   - FC-T1 about M stays as stated, unweakened.

## 3b. Confirmations (FC-A4 condition 2; details in `explain/FC_NET_TABLE.md`)
- **(a) Biases:** the PyTorch q/k/v/o projections and the unembedding have no biases (`bias=False`). The only biases are the LayerNorm affine biases, which Lean includes.
- **(b) Scaling:** `1/√d` is applied once in `snet` (inside `bil`) and once on the query side of `Q2`, which also carries it into `q_tok`, `q_pos` and `qM2`. `sM` and `sM2` add no further scaling, so the scaling is identical.

## 4. Decision requested
Approve FC-A4 (register `FC5Stmt` / `FC5MarginStmt` shapes for M′₂), or amend the shape.

**Author decision (2026-12-24): APPROVED, with conditions.**
1. Register instance theorems (`fc5_s : FC5Stmt θ_s V_s E_s I*`), with `E_s` the frozen FC-DEF-E Lean evaluator and `V_s` the stored projection, both in protected, hash-pinned files. Not the shape alone.
2. Confirm biases and scaling (done, §3b).
3. Before any registration, send the Lean ↔ PyTorch netLogits table together with the model file (`explain/FC_NET_TABLE.md`, `fiveax/models/attn_only.py`).
