import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Quadratic Taylor remainder and leave-one-out influence error

`F` is a gradient field (of the full training objective), `H` its derivative (the Hessian). -/

open scoped RealInnerProductSpace
open Set

namespace FiveAxioms

section Taylor
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Hessian-Lipschitz lemma**: first-order Taylor remainder with the sharp constant `L/2`. -/
theorem taylor_remainder_le {F : E → G} {H : E → E →L[ℝ] G} {L : ℝ}
    (hF : ∀ x, HasFDerivAt F (H x) x) (hL : ∀ x y, ‖H x - H y‖ ≤ L * ‖x - y‖) (x y : E) :
    ‖F y - F x - H x (y - x)‖ ≤ L / 2 * ‖y - x‖ ^ 2 := by
  set v := y - x with hv
  have hg : ∀ t : ℝ, HasDerivAt (fun t : ℝ => F (x + t • v) - F x - t • H x v)
      (H (x + t • v) v - H x v) t := by
    intro t
    have hl : HasDerivAt (fun t : ℝ => x + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have h1 := (hF (x + t • v)).comp_hasDerivAt t hl
    have h2 : HasDerivAt (fun t : ℝ => t • H x v) (H x v) t := by
      simpa using (hasDerivAt_id t).smul_const (H x v)
    exact (h1.sub_const (F x)).sub h2
  have hB : ∀ t : ℝ, HasDerivAt (fun t : ℝ => L / 2 * ‖v‖ ^ 2 * t ^ 2) (L * ‖v‖ ^ 2 * t) t := by
    intro t
    have := (hasDerivAt_pow 2 t).const_mul (L / 2 * ‖v‖ ^ 2)
    convert this using 1
    simp; ring
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (a := (0 : ℝ)) (b := 1) (fun t _ => (hg t).continuousAt.continuousWithinAt)
    (fun t _ => (hg t).hasDerivWithinAt) (by simp) hB (fun t ht => by
      calc ‖H (x + t • v) v - H x v‖ = ‖(H (x + t • v) - H x) v‖ := rfl
        _ ≤ ‖H (x + t • v) - H x‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (L * ‖x + t • v - x‖) * ‖v‖ := by gcongr; exact hL _ _
        _ = L * ‖v‖ ^ 2 * t := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]; ring)
    (right_mem_Icc.mpr zero_le_one)
  simpa [hv] using key

end Taylor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A `μ`-coercive operator expands norms by at least `μ`. -/
theorem coercive_norm_le {A : E →L[ℝ] E} {μ : ℝ} (hA : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪A v, v⟫) (v : E) :
    μ * ‖v‖ ≤ ‖A v‖ := by
  rcases (norm_nonneg v).eq_or_lt with h | h
  · rw [← h]; simp
  · refine le_of_mul_le_mul_right ?_ h
    calc μ * ‖v‖ * ‖v‖ = μ * ‖v‖ ^ 2 := by ring
      _ ≤ ‖A v‖ * ‖v‖ := (hA v).trans (real_inner_le_norm _ _)

/-- **Leave-one-out influence error.** `θ₀` is stationary for the full gradient field `F`; `θ₁` is
stationary after removing an example with gradient `g`, i.e. `F θ₁ = g θ₁`. If `u` solves the
influence equation `H θ₀ u = g θ₁`, the true displacement differs from `u` by at most
`L/(2μ) ‖θ₁ - θ₀‖²`. -/
theorem influence_error {F g : E → E} {H : E → E →L[ℝ] E} {L μ : ℝ} (hμ : 0 < μ)
    (hF : ∀ x, HasFDerivAt F (H x) x) (hL : ∀ x y, ‖H x - H y‖ ≤ L * ‖x - y‖)
    {θ₀ θ₁ u : E} (hA : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪H θ₀ v, v⟫)
    (h₀ : F θ₀ = 0) (h₁ : F θ₁ = g θ₁) (hu : H θ₀ u = g θ₁) :
    ‖(θ₁ - θ₀) - u‖ ≤ L / (2 * μ) * ‖θ₁ - θ₀‖ ^ 2 := by
  have h2 := taylor_remainder_le hF hL θ₀ θ₁
  have h3 := coercive_norm_le hA ((θ₁ - θ₀) - u)
  rw [map_sub, hu, norm_sub_rev (H θ₀ (θ₁ - θ₀))] at h3
  rw [h₀, h₁, sub_zero] at h2
  have h4 : ‖(θ₁ - θ₀) - u‖ * μ ≤ L / 2 * ‖θ₁ - θ₀‖ ^ 2 := by linarith
  calc ‖(θ₁ - θ₀) - u‖ ≤ (L / 2 * ‖θ₁ - θ₀‖ ^ 2) / μ := (le_div_iff₀ hμ).mpr h4
    _ = _ := by field_simp

end FiveAxioms
