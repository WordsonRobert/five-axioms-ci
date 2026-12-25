import Mathlib.Analysis.Convex.Strong.InnerProductSpace
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! # First-order consequences of strong convexity and stability of minimisers -/

open scoped RealInnerProductSpace
open Set Filter Topology

namespace FiveAxioms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {s : Set E} {f : E → ℝ} {μ : ℝ}

/-- Quadratic growth away from a minimiser. -/
theorem quadratic_growth (hf : StrongConvexOn s μ f) {x₀ x : E} (h₀ : x₀ ∈ s) (hx : x ∈ s)
    (hmin : ∀ y ∈ s, f x₀ ≤ f y) : μ / 2 * ‖x - x₀‖ ^ 2 ≤ f x - f x₀ := by
  have key : ∀ t ∈ Ioo (0 : ℝ) 1, (1 - t) * (μ / 2 * ‖x - x₀‖ ^ 2) ≤ f x - f x₀ := by
    intro t ht
    have h1 := hf.2 hx h₀ ht.1.le (sub_nonneg.mpr ht.2.le) (by ring)
    have h2 := hmin _ (hf.1 hx h₀ ht.1.le (sub_nonneg.mpr ht.2.le) (by ring))
    simp only [smul_eq_mul] at h1
    have h3 : t * ((1 - t) * (μ / 2 * ‖x - x₀‖ ^ 2)) ≤ t * (f x - f x₀) := by linarith
    exact le_of_mul_le_mul_left h3 ht.1
  have lim : Tendsto (fun t : ℝ => (1 - t) * (μ / 2 * ‖x - x₀‖ ^ 2)) (𝓝[>] 0)
      (𝓝 (μ / 2 * ‖x - x₀‖ ^ 2)) := by
    have : Continuous fun t : ℝ => (1 - t) * (μ / 2 * ‖x - x₀‖ ^ 2) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto lim ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using key t ht

variable [CompleteSpace E]

/-- First-order lower bound for strongly convex functions. -/
theorem strongConvex_first_order (hf : StrongConvexOn univ μ f) {x g : E}
    (hg : HasGradientAt f g x) (y : E) :
    f x + ⟪g, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  have hd : HasDerivAt (fun t : ℝ => f (x + t • (y - x))) ⟪g, y - x⟫ 0 := by
    have hl : HasDerivAt (fun t : ℝ => x + t • (y - x)) (y - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    have hg' : HasFDerivAt f (InnerProductSpace.toDual ℝ E g) (x + (0 : ℝ) • (y - x)) := by
      simpa using hg.hasFDerivAt
    have h := hg'.comp_hasDerivAt (0 : ℝ) hl
    rw [InnerProductSpace.toDual_apply_apply] at h
    exact h
  have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
    (nhdsWithin_mono (0 : ℝ) (fun t (ht : 0 < t) => ne_of_gt ht) : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0)
  have hr : Tendsto (fun t : ℝ => f y - f x - (1 - t) * (μ / 2 * ‖y - x‖ ^ 2)) (𝓝[>] 0)
      (𝓝 (f y - f x - μ / 2 * ‖y - x‖ ^ 2)) := by
    have : Continuous fun t : ℝ => f y - f x - (1 - t) * (μ / 2 * ‖y - x‖ ^ 2) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have := le_of_tendsto_of_tendsto hs hr (by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    have h1 := hf.2 (mem_univ y) (mem_univ x) ht.1.le (sub_nonneg.mpr ht.2.le) (by ring)
    have e : t • y + (1 - t) • x = x + t • (y - x) := by module
    rw [e] at h1
    simp only [smul_eq_mul, zero_add, zero_smul, add_zero] at h1 ⊢
    rw [inv_mul_le_iff₀ ht.1]
    linarith)
  linarith

/-- Strong monotonicity of the gradient. -/
theorem strongConvex_gradient_mono (hf : StrongConvexOn univ μ f) {x y gx gy : E}
    (hx : HasGradientAt f gx x) (hy : HasGradientAt f gy y) :
    μ * ‖x - y‖ ^ 2 ≤ ⟪gx - gy, x - y⟫ := by
  have h1 := strongConvex_first_order hf hx y
  have h2 := strongConvex_first_order hf hy x
  rw [norm_sub_rev y x] at h1
  have e : ⟪gx, y - x⟫ = -⟪gx, x - y⟫ := by rw [← inner_neg_right, neg_sub]
  rw [e] at h1
  rw [inner_sub_left]
  linarith

/-- **Stability**: distance between two points is controlled by the gradient difference. -/
theorem dist_le_gradient_diff (hμ : 0 < μ) (hf : StrongConvexOn univ μ f) {x y gx gy : E}
    (hx : HasGradientAt f gx x) (hy : HasGradientAt f gy y) :
    ‖x - y‖ ≤ ‖gx - gy‖ / μ := by
  rw [le_div_iff₀ hμ]
  rcases (norm_nonneg (x - y)).eq_or_lt with h | h
  · rw [← h]; simp
  · have h1 := (strongConvex_gradient_mono hf hx hy).trans (real_inner_le_norm _ _)
    refine le_of_mul_le_mul_right ?_ h
    calc ‖x - y‖ * μ * ‖x - y‖ = μ * ‖x - y‖ ^ 2 := by ring
      _ ≤ _ := h1

/-- `‖x - x*‖ ≤ ‖∇f x‖ / μ` when `∇f x* = 0`. -/
theorem dist_minimizer_le (hμ : 0 < μ) (hf : StrongConvexOn univ μ f) {x x₀ g : E}
    (hx : HasGradientAt f g x) (h₀ : HasGradientAt f 0 x₀) : ‖x - x₀‖ ≤ ‖g‖ / μ := by
  simpa using dist_le_gradient_diff hμ hf hx h₀

/-- **Leave-one-out stability.** `θ₀` minimises the full objective `f`; `θ₁` is stationary for
`f - ℓ`. The displacement is at most the deleted example's gradient norm over `μ`. -/
theorem loo_stability (hμ : 0 < μ) (hf : StrongConvexOn univ μ f) {ℓ : E → ℝ} {θ₀ θ₁ g : E}
    (h₀ : HasGradientAt f 0 θ₀) (hℓ : HasGradientAt ℓ g θ₁)
    (h₁ : HasGradientAt (fun θ => f θ - ℓ θ) 0 θ₁) : ‖θ₁ - θ₀‖ ≤ ‖g‖ / μ := by
  refine dist_minimizer_le hμ hf ?_ h₀
  have h := h₁.hasFDerivAt.add hℓ.hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h using 1
  · ext θ; simp
  · simp

end FiveAxioms
