import FiveAxioms.Objective

/-! # T1.5: which dictionary makes the Bayes predictor representable -/

open Finset Real

namespace FiveAxioms

/-- **Counterexample to T1.5 as written.** With the smoothed *probability* as the feature (plus a
bias), three binary contexts with `p* = 1/10, 1/4, 1/2` cannot all be fitted: no readout exists. -/
theorem prob_feature_not_representable :
    ¬ ∃ W : Params (Fin 2) (Fin 3), ∀ p ∈ ({1/10, 1/4, 1/2} : Set ℝ),
      softmax (logits W (WithLp.toLp 2 ![1, p, 1 - p])) 0 = p := by
  rintro ⟨W, h⟩
  have key : ∀ p ∈ ({1/10, 1/4, 1/2} : Set ℝ), 0 < p → p < 1 →
      logits W (WithLp.toLp 2 ![1, p, 1 - p]) 0 - logits W (WithLp.toLp 2 ![1, p, 1 - p]) 1
        = log p - log (1 - p) := by
    intro p hp h0 h1
    have e0 := h p hp
    have hs := sum_softmax (logits W (WithLp.toLp 2 ![1, p, 1 - p]))
    rw [Fin.sum_univ_two, e0] at hs
    have e1 : softmax (logits W (WithLp.toLp 2 ![1, p, 1 - p])) 1 = 1 - p := by linarith
    have l0 := log_softmax (logits W (WithLp.toLp 2 ![1, p, 1 - p])) 0
    have l1 := log_softmax (logits W (WithLp.toLp 2 ![1, p, 1 - p])) 1
    rw [e0] at l0; rw [e1] at l1
    linarith
  have a := key (1/10) (by simp) (by norm_num) (by norm_num)
  have b := key (1/4) (by simp) (by norm_num) (by norm_num)
  have c := key (1/2) (by simp) (by norm_num) (by norm_num)
  have la : log (1/10 : ℝ) - log (1 - 1/10) = -2 * log 3 := by
    rw [← log_div (by norm_num) (by norm_num), show (1/10 : ℝ) / (1 - 1/10) = (3^2)⁻¹ by norm_num,
      log_inv, log_pow]; push_cast; ring
  have lb : log (1/4 : ℝ) - log (1 - 1/4) = -log 3 := by
    rw [← log_div (by norm_num) (by norm_num), show (1/4 : ℝ) / (1 - 1/4) = 3⁻¹ by norm_num,
      log_inv]
  have lc : log (1/2 : ℝ) - log (1 - 1/2) = 0 := by
    rw [show (1 - 1/2 : ℝ) = 1/2 by norm_num, sub_self]
  rw [la] at a; rw [lb] at b; rw [lc] at c
  simp only [logits, Fin.sum_univ_three] at a b c
  simp at a b c
  have : 0 < log (3 : ℝ) := log_pos (by norm_num)
  linarith

variable {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]

/-- **T1.5 (amended).** With `log p*` as the feature the identity readout represents `p*` exactly,
for every positive predictor simultaneously. -/
theorem log_feature_representable :
    ∃ W : Params κ κ, ∀ p : κ → ℝ, (∀ k, 0 < p k) → ∑ k, p k = 1 →
      ∀ k, softmax (logits W (WithLp.toLp 2 fun j => log (p j))) k = p k := by
  refine ⟨WithLp.toLp 2 fun kp => if kp.1 = kp.2 then 1 else 0, fun p hp hs k => ?_⟩
  have : logits (WithLp.toLp 2 fun kp : κ × κ => if kp.1 = kp.2 then (1 : ℝ) else 0)
      (WithLp.toLp 2 fun j => log (p j)) = fun j => log (p j) := by
    ext j; simp [logits]
  rw [this]; exact softmax_log hp hs k

/-- Hence at `λ = 0` the exact predictor is a global minimiser of the population objective. -/
theorem representable_isMinOn {ι ρ : Type*} [Fintype ι] [Fintype ρ] {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (ex : ι → Example κ ρ) {W : Params κ ρ}
    (h : ∀ i k, softmax (logits W (ex i).φ) k = (ex i).target k) :
    IsMinOn (obj w ex 0) Set.univ W := by
  rw [isMinOn_obj_iff hw ex le_rfl]
  have : ∀ i, ceGrad W (ex i) = 0 := fun i => by ext kp; simp [ceGrad, outer, h i]
  simp [gradObj, this]

end FiveAxioms
