import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Definitions used by the frozen statements (PROTECTED once a human signs off B1)

Everything is a finite sum over a `Fintype`. Targets are probability vectors, so hard labels,
the population objective, and masked or renormalised deletion are all choices of `target`/weights. -/

open Finset Real

namespace FiveAxioms

/-- Partition function `∑ exp zᵢ`. -/
noncomputable def partition {κ : Type*} [Fintype κ] (z : κ → ℝ) : ℝ := ∑ i, exp (z i)

/-- Log-sum-exp. -/
noncomputable def lse {κ : Type*} [Fintype κ] (z : κ → ℝ) : ℝ := log (partition z)

/-- Softmax. -/
noncomputable def softmax {κ : Type*} [Fintype κ] (z : κ → ℝ) (i : κ) : ℝ :=
  exp (z i) / partition z

/-- Readout weights with the Frobenius norm. -/
abbrev Params (κ ρ : Type*) := EuclideanSpace ℝ (κ × ρ)

/-- A context: feature vector and target next-token distribution (one-hot for a hard label). -/
structure Example (κ ρ : Type*) where
  φ : EuclideanSpace ℝ ρ
  target : κ → ℝ

section
variable {κ ρ ι : Type*} [Fintype κ] [Fintype ρ] [Fintype ι]

/-- `W φ`. -/
noncomputable def logits (W : Params κ ρ) (φ : EuclideanSpace ℝ ρ) (k : κ) : ℝ :=
  ∑ p, W (k, p) * φ p

/-- Cross-entropy of the readout on one example. -/
noncomputable def ce (W : Params κ ρ) (e : Example κ ρ) : ℝ :=
  lse (logits W e.φ) - ∑ k, e.target k * logits W e.φ k

/-- `r ⊗ φ`. -/
noncomputable def outer (r : κ → ℝ) (φ : EuclideanSpace ℝ ρ) : Params κ ρ :=
  WithLp.toLp 2 fun kp => r kp.1 * φ kp.2

/-- `(softmax (W φ) - target) ⊗ φ`. -/
noncomputable def ceGrad (W : Params κ ρ) (e : Example κ ρ) : Params κ ρ :=
  outer (fun k => softmax (logits W e.φ) k - e.target k) e.φ

/-- Weighted ridge-regularised objective. `w i = 1/n` is the training objective. -/
noncomputable def obj (w : ι → ℝ) (ex : ι → Example κ ρ) (lam : ℝ) (W : Params κ ρ) : ℝ :=
  ∑ i, w i * ce W (ex i) + lam / 2 * ‖W‖ ^ 2

/-- Its gradient. -/
noncomputable def gradObj (w : ι → ℝ) (ex : ι → Example κ ρ) (lam : ℝ) (W : Params κ ρ) :
    Params κ ρ :=
  ∑ i, w i • ceGrad W (ex i) + lam • W

/-- Mean-loss weights of the sub-dataset `s` (deleted examples get weight `0`). -/
noncomputable def meanWeights [DecidableEq ι] (s : Finset ι) (i : ι) : ℝ :=
  if i ∈ s then 1 / (s.card : ℝ) else 0

/-- Deletion as implemented by trainer E3: drop `d`, keep the normaliser `1/n`. -/
noncomputable def maskedWeights [DecidableEq ι] (d : Finset ι) (i : ι) : ℝ :=
  if i ∈ d then 0 else 1 / (Fintype.card ι : ℝ)
end

/-! ## The axioms, as hypotheses. A2 and A3 follow the author decisions of 2026-12-22 (Q6). -/

/-- Observable quantities of a training run and of its document-deleted counterparts.
`Feat` indexes the candidate features that can enter at a saddle. -/
structure Run (κ ρ ι Ctx Doc Feat : Type*) where
  /-- network logits at step `t` -/
  net : ℕ → Ctx → κ → ℝ
  /-- readout at step `t` -/
  W : ℕ → Params κ ρ
  /-- plateau index at step `t` -/
  stage : ℕ → ℕ
  /-- active features on each plateau -/
  Φ : ℕ → Ctx → EuclideanSpace ℝ ρ
  /-- steps that lie in a plateau window (detected by the pre-registered rule) -/
  onPlateau : ℕ → Prop
  /-- gain of feature `f`, recomputed at plateau `k` -/
  gainAt : ℕ → Feat → ℝ
  /-- the feature that enters at saddle `k` -/
  next : ℕ → Feat
  /-- escape time of each saddle -/
  esc : ℕ → ℝ
  /-- escape time after deleting a document -/
  escDel : Doc → ℕ → ℝ
  /-- number of examples in a document -/
  size : Doc → ℕ

section
variable {κ ρ ι Ctx Doc Feat : Type*} [Fintype κ] [Fintype ρ] [Fintype ι]

/-- A1: logits are a readout of a finite feature dictionary, up to `δ`. -/
structure A1FiniteDictionary (R : Run κ ρ ι Ctx Doc Feat) (δ : ℝ) : Prop where
  decomp : ∀ t c k, |R.net t c k - logits (R.W t) (R.Φ (R.stage t) c) k| ≤ δ

/-- A2 (approximate, plateau-only): on each plateau window the readout is within `δ₂` of a
minimiser of the regularised objective over the active features. Checked by `a2_of_certificate`. -/
structure A2PlateauOptimality (R : Run κ ρ ι Ctx Doc Feat) (w : ι → ℝ) (ctx : ι → Ctx)
    (target : ι → κ → ℝ) (lam δ₂ : ℝ) : Prop where
  near : ∀ t, R.onPlateau t → ∃ Wst : Params κ ρ,
    IsMinOn (obj w (fun i => ⟨R.Φ (R.stage t) (ctx i), target i⟩) lam) Set.univ Wst ∧
      ‖R.W t - Wst‖ ≤ δ₂

/-- Accumulated gain of feature `f` before saddle `k`: plateau `j` spans `[esc j, esc (j+1))` and
contributes `gainAt j f · (esc (j+1) - esc j)`. -/
noncomputable def accGain (R : Run κ ρ ι Ctx Doc Feat) (k : ℕ) (f : Feat) : ℝ :=
  ∑ j ∈ Finset.range k, R.gainAt j f * (R.esc (j + 1) - R.esc j)

/-- A3 (accumulated-gain law, author decision round 3): the feature entering at saddle `k` is new and
its accumulated gain is `log (θ/σ₀)` up to `C`; no feature still inactive after saddle `k` has
accumulated more than `log (θ/σ₀) + C`. Greedy ordering is the constant-gain special case. -/
structure A3AccumulatedGain (R : Run κ ρ ι Ctx Doc Feat) (θ σ₀ C : ℝ) : Prop where
  fresh : ∀ k, ∀ j < k, R.next j ≠ R.next k
  enters : ∀ k, |accGain R (k + 1) (R.next k) - Real.log (θ / σ₀)| ≤ C
  none_early : ∀ k f, (∀ j ≤ k, R.next j ≠ f) → accGain R (k + 1) f ≤ Real.log (θ / σ₀) + C

/-- A4 (escape shift): deleting a document with `m` of `n` examples moves escape times by at most
`C m / n`. The readout part of deletion is tested empirically (H4). -/
structure A4EscapeShift (R : Run κ ρ ι Ctx Doc Feat) (C : ℝ) : Prop where
  shift : ∀ d k, |R.escDel d k - R.esc k| ≤ C * R.size d / Fintype.card ι
end

/-- Restricted minimal objectives of the finite ICL/memorisation model (docs/T41B.md): memorising `M`
tasks costs `λ/2 · ∑ u m` (gauge-fixed squared norm of each task's log-probability row); ICL pays the
Bayes excess loss `Δ` and a fixed readout cost `c`. `H` is the common loss of the memorising readout. -/
noncomputable def fMem (H lam : ℝ) (u : ℕ → ℝ) (M : ℕ) : ℝ := H + lam / 2 * ∑ m ∈ Finset.range M, u m

/-- See `fMem`. -/
noncomputable def fIcl (H Δ lam c : ℝ) (_M : ℕ) : ℝ := H + Δ + lam / 2 * c

/-- A trajectory with `x(g - εx) ≤ x' ≤ x(g + εx)` that starts at `σ` and first reaches `θ` at `τ`. -/
def Escape (g ε θ σ τ : ℝ) : Prop :=
  0 < τ ∧ ∃ x x' : ℝ → ℝ, x 0 = σ ∧ x τ = θ ∧ ∀ t ∈ Set.Icc 0 τ, HasDerivAt x (x' t) t ∧
    0 < x t ∧ x t ≤ θ ∧ x t * (g - ε * x t) ≤ x' t ∧ x' t ≤ x t * (g + ε * x t)

end FiveAxioms
