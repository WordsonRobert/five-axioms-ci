import FiveAxioms.L2BDefs

/-! # Phase FC (explain/FC_PREREG.md): exact semantics of the A0 network's logits and of the read-off mechanism M's logits

Extends `L2W` (layer-1 + layer-2 scores, `L2BDefs`) with the remaining weights of `attn_only.Transformer`: layer-2 value/output maps,
the final LayerNorm affine, and the unembedding. Mirrors `analysis/x_l2_common.fwd` (network) and `fiveax.explain.mech_ln.mech_logits`
with `scores = "readoff"` (M). Definitions only; the FC statements below are `Prop`s, frozen at FC0, with the bound `E` a parameter
(its definition FC-DEF-E is frozen at FC3, inside the FC0 complexity cap). -/

open Finset

namespace FiveAxioms.X

/-- Full A0 weights. -/
structure L3W (K T d : ℕ) extends L2W K T d where
  Wv2 : Fin d → Fin d → ℚ
  Wo2 : Fin d → Fin d → ℚ
  gf : Fin d → ℚ
  bf : Fin d → ℚ
  U : Fin d → Fin K → ℚ

variable {K T d : ℕ}

/-- Causal softmax row over keys `j ≤ i` of a score function. -/
noncomputable def csm (s : Fin T → Fin T → ℝ) (i j : Fin T) : ℝ :=
  if j ≤ i then Real.exp (s i j) / ∑ j' ∈ Finset.univ.filter (· ≤ i), Real.exp (s i j') else 0

namespace L3W

/-- Final-LN output (affine included). -/
noncomputable def ellf (θ : L3W K T d) (x : Fin d → ℝ) : Fin d → ℝ := fun e => (θ.gf e : ℝ) * ln0 lnEps x e + θ.bf e

/-- Layer-2 value-output of an LN2 output `u`: `u Wv2 Wo2`. -/
noncomputable def val2 (θ : L3W K T d) (u : Fin d → ℝ) : Fin d → ℝ := vm (vm u θ.Wv2) θ.Wo2

/-- Unembedding of a final-LN output. -/
noncomputable def unemb (θ : L3W K T d) (u : Fin d → ℝ) : Fin K → ℝ := fun y => ∑ e, u e * (θ.U e y : ℝ)

/-- The trained network's layer-2 attention. -/
noncomputable def attn2 (θ : L3W K T d) (c : Fin T → Fin K) : Fin T → Fin T → ℝ := csm (θ.toL2W.snet c)

/-- The trained network's residual after layer 2. -/
noncomputable def h2 (θ : L3W K T d) (c : Fin T → Fin K) (i : Fin T) : Fin d → ℝ := fun e =>
  θ.toL2W.h1 c i e + ∑ j, θ.attn2 c i j * θ.val2 (θ.toL2W.ell (θ.toL2W.h1 c j)) e

/-- The trained network's logits at position `i`. -/
noncomputable def netLogits (θ : L3W K T d) (c : Fin T → Fin K) (i : Fin T) : Fin K → ℝ := θ.unemb (θ.ellf (θ.h2 c i))

/-- M's layer-2 attention: causal softmax of the read-off scores `sM`. -/
noncomputable def attnM (θ : L3W K T d) (c : Fin T → Fin K) : Fin T → Fin T → ℝ := csm (θ.toL2W.sM c)

/-- M's residual: read-off layer-1 residual `R1` plus `attnM`-mixture of the read-off value table `Vt = LN2(R1) Wv2 Wo2`. -/
noncomputable def hM (θ : L3W K T d) (c : Fin T → Fin K) (i : Fin T) : Fin d → ℝ := fun e =>
  θ.toL2W.R1 (c (prv i)) (c i) i e +
    ∑ j, θ.attnM c i j * θ.val2 (θ.toL2W.ell (θ.toL2W.R1 (c (prv j)) (c j) j)) e

/-- M's logits at position `i`. -/
noncomputable def mechLogits (θ : L3W K T d) (c : Fin T → Fin K) (i : Fin T) : Fin K → ℝ := θ.unemb (θ.ellf (θ.hM c i))

end L3W

/-- Centred logit gap at output `y` (the error metric of X9, `fiveax.explain.mech.eps`, is its max over `y`). -/
noncomputable def cgap (u v : Fin K → ℝ) (y : Fin K) : ℝ := (u y - v y) - (∑ z, (u z - v z)) / K

/-- FC-T1 statement shape: for every context and every query position `1 ≤ i ≤ imax`, every centred logit gap between the network
and M is at most `E c i`. `E` is the FC-DEF-E bound (frozen at FC3); `imax` is the certified position range (FC_PREREG §2). -/
def FCStmt (θ : L3W K T d) (E : (Fin T → Fin K) → Fin T → ℚ) (imax : ℕ) : Prop :=
  ∀ (c : Fin T → Fin K) (i : Fin T), 1 ≤ i.val → i.val ≤ imax → ∀ y : Fin K,
    |cgap (θ.netLogits c i) (θ.mechLogits c i) y| ≤ (E c i : ℝ)

/-- FC-T3a shape: if M's top logit beats every other by more than `2 E`, the network has the same strict argmax. -/
def FCMarginStmt (θ : L3W K T d) (E : (Fin T → Fin K) → Fin T → ℚ) (imax : ℕ) : Prop :=
  ∀ (c : Fin T → Fin K) (i : Fin T) (y : Fin K), 1 ≤ i.val → i.val ≤ imax →
    (∀ z, z ≠ y → θ.mechLogits c i z + 2 * (E c i : ℝ) < θ.mechLogits c i y) →
    ∀ z, z ≠ y → θ.netLogits c i z < θ.netLogits c i y

/-! ## FC-T5 for the DECISION rung M′₂ (FC_PREREG §2, §4; mechanism as amended by FC-A3, statement shape FC-A4)

M′₂ keeps the network's exact layer 1 (`h1`) and its exact layer-2 keys, values, final LN and unembedding. It replaces the layer-2 query
by the read-off query `q_tok[x_i] + q_pos[i]` (`L2W.qtok`, `L2W.qpos`, computed from the weights) plus the rank-`r` correction
`Er = (Q2 − q_tok − q_pos) V Vᵀ`, where `Q2` is the weight-derived read-off query grid and `V : Fin d → Fin r → ℚ` is the one stored
object (the top-`r` right singular vectors of `Q2 − q_tok − q_pos`, rounded to dyadics; FC-A3). -/

namespace L3W

/-- M′₂'s layer-2 query for the atom `(a, b, i)`. -/
noncomputable def qM2 {r : ℕ} (θ : L3W K T d) (V : Fin d → Fin r → ℚ) (a b : Fin K) (i : Fin T) : Fin d → ℝ := fun f =>
  θ.toL2W.qtok b f + θ.toL2W.qpos i f +
    ∑ k, (∑ g, (θ.toL2W.Q2 a b i g - θ.toL2W.qtok b g - θ.toL2W.qpos i g) * (V g k : ℝ)) * (V f k : ℝ)

/-- M′₂'s layer-2 score: its query against the network's exact layer-2 key `LN2(h1_j) Wk2`. -/
noncomputable def sM2 {r : ℕ} (θ : L3W K T d) (V : Fin d → Fin r → ℚ) (c : Fin T → Fin K) (i j : Fin T) : ℝ :=
  ∑ f, θ.qM2 V (c (prv i)) (c i) i f * vm (θ.toL2W.ell (θ.toL2W.h1 c j)) θ.Wk2 f

/-- M′₂'s residual: exact `h1` plus its attention mixture of the exact layer-2 values. -/
noncomputable def hM2 {r : ℕ} (θ : L3W K T d) (V : Fin d → Fin r → ℚ) (c : Fin T → Fin K) (i : Fin T) : Fin d → ℝ := fun e =>
  θ.toL2W.h1 c i e + ∑ j, csm (θ.sM2 V c) i j * θ.val2 (θ.toL2W.ell (θ.toL2W.h1 c j)) e

/-- M′₂'s logits at position `i`. -/
noncomputable def mech2Logits {r : ℕ} (θ : L3W K T d) (V : Fin d → Fin r → ℚ) (c : Fin T → Fin K) (i : Fin T) : Fin K → ℝ :=
  θ.unemb (θ.ellf (θ.hM2 V c i))

end L3W

/-- FC-T5 statement shape (FC-A4): FC-T1 with M replaced by the DECISION rung M′₂. For every context and every query position
`1 ≤ i ≤ imax`, every centred logit gap between the network and M′₂ is at most `E c i`. -/
def FC5Stmt {r : ℕ} (θ : L3W K T d) (V : Fin d → Fin r → ℚ) (E : (Fin T → Fin K) → Fin T → ℚ) (imax : ℕ) : Prop :=
  ∀ (c : Fin T → Fin K) (i : Fin T), 1 ≤ i.val → i.val ≤ imax → ∀ y : Fin K,
    |cgap (θ.netLogits c i) (θ.mech2Logits V c i) y| ≤ (E c i : ℝ)

/-- FC-T3a for M′₂: margin `> 2E` over M′₂'s logits gives the same strict argmax for the network. -/
def FC5MarginStmt {r : ℕ} (θ : L3W K T d) (V : Fin d → Fin r → ℚ) (E : (Fin T → Fin K) → Fin T → ℚ) (imax : ℕ) : Prop :=
  ∀ (c : Fin T → Fin K) (i : Fin T) (y : Fin K), 1 ≤ i.val → i.val ≤ imax →
    (∀ z, z ≠ y → θ.mech2Logits V c i z + 2 * (E c i : ℝ) < θ.mech2Logits V c i y) →
    ∀ z, z ≠ y → θ.netLogits c i z < θ.netLogits c i y

end FiveAxioms.X
