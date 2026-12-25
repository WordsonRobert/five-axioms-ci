import FiveAxioms.ExplainDefs

/-! # A10 L2-B: exact semantics of the A0 layer-2 attention score and of the read-off M's score

Row-vector convention as in `ExplainDefs` (`vm v M = v M`). The model is `attn_only.Transformer`: pre-LayerNorm, one head, no biases,
LN eps `1e-5`. Layer 1 is exactly `L1W` (the object of the A8 theorem); layer 1 writes `LN1(h0) Wv Wo` into the residual; layer 2 scores
are `(LN2(h1_i) Wq2) · (LN2(h1_j) Wk2) / √d`. The read-off M (`fiveax/explain/mech_ln.py`, `readoff` and `scores_M`) replaces the
layer-1 attention by exact previous-token attention (`R1`), and the layer-2 query by `q_tok[x_i] + q_pos[i]` (grid averages of `Q2`). -/

open Finset

namespace FiveAxioms.X

/-- Weights used by L2-B: the layer-1 weights of A8, layer-1 value/output maps, LN2 affine and layer-2 query/key maps. -/
structure L2W (K T d : ℕ) extends L1W K T d where
  Wv : Fin d → Fin d → ℚ
  Wo : Fin d → Fin d → ℚ
  g2 : Fin d → ℚ
  b2 : Fin d → ℚ
  Wq2 : Fin d → Fin d → ℚ
  Wk2 : Fin d → Fin d → ℚ

variable {K T d : ℕ}

/-- Previous position, with `prv 0 = 0` (as `fiveax.explain.mech_ln.prev`). -/
def prv (j : Fin T) : Fin T := ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩

namespace L2W

/-- Embedding of token `t` at position `k`. -/
noncomputable def e0 (θ : L2W K T d) (t : Fin K) (k : Fin T) : Fin d → ℝ := fun e => (θ.E t e : ℝ) + θ.P k e

/-- Layer-1 value-output vector of token `t` at position `k`: `LN1(h0) Wv Wo`. -/
noncomputable def v1 (θ : L2W K T d) (t : Fin K) (k : Fin T) : Fin d → ℝ := vm (vm (θ.toL1W.u t k) θ.Wv) θ.Wo

/-- Residual stream after layer 1 (causal attention: `L1W.attn` is zero for keys after the query). -/
noncomputable def h1 (θ : L2W K T d) (c : Fin T → Fin K) (j : Fin T) : Fin d → ℝ :=
  fun e => θ.e0 (c j) j e + ∑ k, θ.toL1W.attn c j k * θ.v1 (c k) k e

/-- LN2 output (affine included). -/
noncomputable def ell (θ : L2W K T d) (x : Fin d → ℝ) : Fin d → ℝ := fun e => (θ.g2 e : ℝ) * ln0 lnEps x e + θ.b2 e

/-- Layer-2 bilinear score form. -/
noncomputable def bil (θ : L2W K T d) (u w : Fin d → ℝ) : ℝ := (∑ f, vm u θ.Wq2 f * vm w θ.Wk2 f) / Real.sqrt d

/-- The trained model's layer-2 attention score of query `i` on key `j`. -/
noncomputable def snet (θ : L2W K T d) (c : Fin T → Fin K) (i j : Fin T) : ℝ := θ.bil (θ.ell (θ.h1 c i)) (θ.ell (θ.h1 c j))

/-- Read-off residual after layer 1 for previous token `a`, token `b`, position `j` (`mech_ln.tables`). -/
noncomputable def R1 (θ : L2W K T d) (a b : Fin K) (j : Fin T) : Fin d → ℝ := fun e => θ.e0 b j e + θ.v1 a (prv j) e

/-- Read-off layer-2 query grid `Q2 = LN2(R1) Wq2 / √d`. -/
noncomputable def Q2 (θ : L2W K T d) (a b : Fin K) (i : Fin T) : Fin d → ℝ := fun f => vm (θ.ell (θ.R1 a b i)) θ.Wq2 f / Real.sqrt d

/-- Read-off layer-2 key table `K2 = LN2(R1) Wk2`. -/
noncomputable def K2 (θ : L2W K T d) (a b : Fin K) (j : Fin T) : Fin d → ℝ := vm (θ.ell (θ.R1 a b j)) θ.Wk2

/-- `q_pos[i] = mean_{a,b} Q2[a,b,i]`. -/
noncomputable def qpos (θ : L2W K T d) (i : Fin T) : Fin d → ℝ := fun f => (∑ a, ∑ b, θ.Q2 a b i f) / ((K : ℝ) * K)

/-- `q_tok[b] = mean_{a,i} Q2[a,b,i] − mean_{a,b,i} Q2`. -/
noncomputable def qtok (θ : L2W K T d) (b : Fin K) : Fin d → ℝ := fun f =>
  (∑ a, ∑ i, θ.Q2 a b i f) / ((K : ℝ) * T) - (∑ a, ∑ b', ∑ i, θ.Q2 a b' i f) / ((K : ℝ) * K * T)

/-- The read-off M's layer-2 score `(q_tok[x_i] + q_pos[i]) · K2[x_{prev j}, x_j, j]` (`mech_ln.scores_M`). -/
noncomputable def sM (θ : L2W K T d) (c : Fin T → Fin K) (i j : Fin T) : ℝ :=
  ∑ f, (θ.qtok (c i) f + θ.qpos i f) * θ.K2 (c (prv j)) (c j) j f

end L2W

/-- Leak bound at scale `2^20`, rounded up from the A8 table (scale `2^30`). -/
def lamP (l30 : ℤ) : ℤ := -((-l30) / 2 ^ 10)

/-- λ bucket: the number of thresholds `round(2^20·{0.05, 0.1, 0.2, 0.5, 1})` strictly below `lp`, capped at 4. -/
def bkt (lp : ℤ) : ℕ := min 4 (([52429, 104858, 209715, 524288, 1048576] : List ℤ).countP (fun t => decide (t < lp)))

/-- The L2-B statement (explain/PREREG_L2.md, L2B_DESIGN.md): for every context and every clean query position `1 ≤ i ≤ imax`, key
`j ≤ i`, the gap between the trained layer-2 score and the read-off score is at most the cell entry
`Δ̂[i, j, B(λ_i), B(λ_j), matched] / 2^20`. `B(λ_j)` is `0` at `j = 0`; `matched` means `j ≥ 1` and `x_{j−1} = x_i`. -/
def L2Stmt (θ : L2W K T d) (lam : Fin K → Fin K → Fin T → ℤ) (Dhat : ℕ → ℕ → ℕ → ℕ → Bool → ℤ) (imax : ℕ) : Prop :=
  ∀ (c : Fin T → Fin K) (i j : Fin T), 1 ≤ i.val → i.val ≤ imax → j ≤ i →
    |θ.snet c i j - θ.sM c i j| ≤
      (Dhat i.val j.val (bkt (lamP (lam (c (prv i)) (c i) i))) (if j.val = 0 then 0 else bkt (lamP (lam (c (prv j)) (c j) j)))
        (decide (1 ≤ j.val ∧ c (prv j) = c i)) : ℝ) / 2 ^ 20

end FiveAxioms.X
