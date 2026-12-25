import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import FiveAxioms.Defs

/-! # Saddle-escape times (T3) and the phase boundary (T4.1) -/

open Real Set Filter Topology

namespace FiveAxioms

/-- **T3.2.** Escape time of `x' = g x + O(ε x²)`. `τ` is a time with `x τ = θ` before which
`x` stays in `(0, θ]`. -/
theorem perturbed_escape_bounds {x x' : ℝ → ℝ} {g ε θ σ τ : ℝ} (hτ : 0 < τ) (hε : 0 ≤ ε)
    (hgap : ε * θ < g) (hd : ∀ t ∈ Icc 0 τ, HasDerivAt x (x' t) t)
    (hx : ∀ t ∈ Icc 0 τ, 0 < x t ∧ x t ≤ θ) (h0 : x 0 = σ) (h1 : x τ = θ)
    (hode : ∀ t ∈ Icc 0 τ, |x' t - g * x t| ≤ ε * x t ^ 2) :
    log (θ / σ) / (g + ε * θ) ≤ τ ∧ τ ≤ log (θ / σ) / (g - ε * θ) := by
  have mem0 : (0 : ℝ) ∈ Icc 0 τ := left_mem_Icc.mpr hτ.le
  have memτ : τ ∈ Icc 0 τ := right_mem_Icc.mpr hτ.le
  have hσ : 0 < σ := h0 ▸ (hx 0 mem0).1
  have hθ : 0 < θ := h1 ▸ (hx τ memτ).1
  have hL : ∀ t ∈ Icc 0 τ, HasDerivAt (fun t => log (x t)) (x' t / x t) t :=
    fun t ht => (hd t ht).log (hx t ht).1.ne'
  have hc : ContinuousOn (fun t => log (x t)) (Icc 0 τ) :=
    fun t ht => (hL t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hcm, hce⟩ := exists_hasDerivAt_eq_slope (fun t => log (x t)) (fun t => x' t / x t)
    hτ hc fun t ht => hL t (Ioo_subset_Icc_self ht)
  have hcm' := Ioo_subset_Icc_self hcm
  obtain ⟨xp, xle⟩ := hx c hcm'
  have ho := abs_le.mp (hode c hcm')
  have hq : ε * x c ^ 2 ≤ ε * θ * x c := by
    have := mul_le_mul_of_nonneg_left xle (mul_nonneg hε xp.le)
    nlinarith
  have hs : log (θ / σ) = x' c / x c * τ := by
    rw [hce, h0, h1, log_div hθ.ne' hσ.ne', sub_zero, div_mul_cancel₀ _ hτ.ne']
  have up : x' c / x c ≤ g + ε * θ := by rw [div_le_iff₀ xp]; linarith [ho.2]
  have lo : g - ε * θ ≤ x' c / x c := by rw [le_div_iff₀ xp]; linarith [ho.1]
  have hεθ : 0 ≤ ε * θ := mul_nonneg hε hθ.le
  constructor
  · rw [div_le_iff₀ (by linarith), hs, mul_comm τ]
    exact mul_le_mul_of_nonneg_right up hτ.le
  · rw [le_div_iff₀ (by linarith), hs, mul_comm τ]
    exact mul_le_mul_of_nonneg_right lo hτ.le

/-- **T3.1.** Exact escape time of `x' = g x`. -/
theorem linear_escape_time {x : ℝ → ℝ} {g θ σ τ : ℝ} (hτ : 0 < τ) (hg : 0 < g)
    (hd : ∀ t ∈ Icc 0 τ, HasDerivAt x (g * x t) t)
    (hx : ∀ t ∈ Icc 0 τ, 0 < x t ∧ x t ≤ θ) (h0 : x 0 = σ) (h1 : x τ = θ) :
    τ = log (θ / σ) / g := by
  have := perturbed_escape_bounds (ε := 0) hτ le_rfl (by simpa using hg) hd hx h0 h1
    (fun t _ => by simp)
  simp only [zero_mul, add_zero, sub_zero] at this
  exact le_antisymm this.2 this.1

/-- **T3.3.** Gradient-descent version: two-sided geometric bounds up to the escape step. -/
theorem discrete_escape {x e : ℕ → ℝ} {η g ε θ : ℝ} (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hgap : ε * θ ≤ g) (h0 : 0 < x 0) (hstep : ∀ k, x (k + 1) = (1 + η * g) * x k + e k)
    (he : ∀ k, |e k| ≤ η * ε * x k ^ 2) (n : ℕ) (hle : ∀ k < n, x k ≤ θ) :
    x 0 * (1 + η * (g - ε * θ)) ^ n ≤ x n ∧ x n ≤ x 0 * (1 + η * (g + ε * θ)) ^ n := by
  have hA : 0 ≤ η * (g - ε * θ) := mul_nonneg hη (sub_nonneg.mpr hgap)
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨l, u⟩ := ih fun k hk => hle k (hk.trans n.lt_succ_self)
    have xp : 0 < x n := lt_of_lt_of_le (by positivity) l
    have xθ := hle n n.lt_succ_self
    have ee := abs_le.mp (he n)
    have hq : η * ε * x n ^ 2 ≤ η * (ε * θ) * x n := by
      have := mul_le_mul_of_nonneg_left xθ (mul_nonneg (mul_nonneg hη hε) xp.le)
      nlinarith
    have hB : 0 ≤ 1 + η * (g + ε * θ) := by
      have : 0 ≤ η * (ε * θ) := mul_nonneg hη (mul_nonneg hε (xp.le.trans xθ))
      nlinarith
    rw [hstep, pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
    constructor
    · have := mul_le_mul_of_nonneg_right l (by linarith : 0 ≤ 1 + η * (g - ε * θ))
      nlinarith [ee.1]
    · have := mul_le_mul_of_nonneg_right u hB
      nlinarith [ee.2]

/-- If two plateau lengths are `log (θ/σ₀)/g + O(1)` for small `σ₀`, their ratio tends to `g₁/g₂`.
Used by T3.4, which derives the `O(1)` from the sharp escape bounds. -/
theorem timing_ratio_limit_of_bounded {a b : ℝ → ℝ} {θ g₁ g₂ C : ℝ} (hθ : 0 < θ) (h₁ : 0 < g₁)
    (h₂ : 0 < g₂) (ha : ∀ σ ∈ Ioo 0 θ, |a σ - log (θ / σ) / g₁| ≤ C)
    (hb : ∀ σ ∈ Ioo 0 θ, |b σ - log (θ / σ) / g₂| ≤ C) :
    Tendsto (fun σ => b σ / a σ) (𝓝[>] 0) (𝓝 (g₁ / g₂)) := by
  have hL : Tendsto (fun σ : ℝ => log (θ / σ)) (𝓝[>] 0) atTop :=
    tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hθ)
  have aux : ∀ {f : ℝ → ℝ} {g : ℝ}, (∀ σ ∈ Ioo 0 θ, |f σ - log (θ / σ) / g| ≤ C) →
      Tendsto (fun σ => f σ / log (θ / σ)) (𝓝[>] 0) (𝓝 (1 / g)) := by
    intro f g hf
    have h0 : Tendsto (fun σ : ℝ => C / log (θ / σ)) (𝓝[>] 0) (𝓝 0) := hL.const_div_atTop C
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
    filter_upwards [hL.eventually_gt_atTop 0, Ioo_mem_nhdsGT hθ] with σ hσ hpos
    have : f σ / log (θ / σ) - 1 / g = (f σ - log (θ / σ) / g) / log (θ / σ) := by
      field_simp
    rw [this, norm_div, Real.norm_of_nonneg hσ.le, Real.norm_eq_abs]
    exact div_le_div_of_nonneg_right (hf σ hpos) hσ.le
  have h := (aux hb).div (aux ha) (by positivity)
  have e : 1 / g₂ / (1 / g₁) = g₁ / g₂ := by field_simp
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [hL.eventually_gt_atTop 0] with σ hσ
  exact div_div_div_cancel_right₀ hσ.ne' _ _

/-- **T4.1 (amended).** A strictly increasing gap that is non-positive at `0` and eventually
positive has a threshold diversity. The two sign hypotheses cannot be dropped. -/
theorem icl_vs_memo_boundary {Ficl Fmem : ℕ → ℝ} (h : StrictMono fun M => Fmem M - Ficl M)
    (h0 : Fmem 0 ≤ Ficl 0) (h1 : ∃ M, Ficl M < Fmem M) :
    ∃ Mstar, ∀ M, Mstar < M ↔ Ficl M < Fmem M := by
  classical
  have hs := Nat.find_spec h1
  have hne : Nat.find h1 ≠ 0 := fun e => by rw [e] at hs; linarith
  refine ⟨Nat.find h1 - 1, fun M => ⟨fun hM => ?_, fun hM => ?_⟩⟩
  · have hm : Fmem (Nat.find h1) - Ficl (Nat.find h1) ≤ Fmem M - Ficl M :=
      h.monotone (show Nat.find h1 ≤ M by omega)
    linarith
  · have := Nat.find_min' h1 hM
    omega

/-- Without the sign hypothesis T4.1 fails: here memorisation never wins. -/
theorem icl_vs_memo_needs_sign_change :
    ∃ Ficl Fmem : ℕ → ℝ, StrictMono (fun M => Fmem M - Ficl M) ∧
      ¬ ∃ Mstar, ∀ M, Mstar < M ↔ Ficl M < Fmem M := by
  refine ⟨fun _ => 0, fun M => M + 1, fun a b hab => by simpa using hab, ?_⟩
  rintro ⟨Ms, h⟩
  exact lt_irrefl Ms ((h Ms).mpr (by positivity))

/-- **T3.2 (sharp, author decision Q5).** If `x(g - εx) ≤ x' ≤ x(g + εx)` on `[0, τ]`, `x` stays in
`(0, θ]`, starts at `σ` and reaches `θ` at `τ`, and `εθ < g`, then
`log(θ/σ)/g - log(1 + εθ/g)/g ≤ τ ≤ log(θ/σ)/g - log(1 - εθ/g)/g`.
Proof: `log x - log(g ± εx)` has derivative `g x'/(x(g ± εx))`, which is `≤ g`, resp. `≥ g`. -/
theorem sharp_escape_bounds {x x' : ℝ → ℝ} {g ε θ σ τ : ℝ} (hτ : 0 < τ) (hε : 0 ≤ ε)
    (hgap : ε * θ < g) (hd : ∀ t ∈ Icc 0 τ, HasDerivAt x (x' t) t)
    (hx : ∀ t ∈ Icc 0 τ, 0 < x t ∧ x t ≤ θ) (h0 : x 0 = σ) (h1 : x τ = θ)
    (hlo : ∀ t ∈ Icc 0 τ, x t * (g - ε * x t) ≤ x' t)
    (hhi : ∀ t ∈ Icc 0 τ, x' t ≤ x t * (g + ε * x t)) :
    log (θ / σ) / g - log (1 + ε * θ / g) / g ≤ τ ∧
      τ ≤ log (θ / σ) / g - log (1 - ε * θ / g) / g := by
  have mem0 : (0 : ℝ) ∈ Icc 0 τ := left_mem_Icc.mpr hτ.le
  have memτ : τ ∈ Icc 0 τ := right_mem_Icc.mpr hτ.le
  have hσ : 0 < σ := h0 ▸ (hx 0 mem0).1
  have hθ : 0 < θ := h1 ▸ (hx τ memτ).1
  have hεθ : 0 ≤ ε * θ := mul_nonneg hε hθ.le
  have hg : 0 < g := by linarith
  have hεσ : ε * σ ≤ ε * θ := mul_le_mul_of_nonneg_left (h0 ▸ (hx 0 mem0).2) hε
  have hεσ0 : 0 ≤ ε * σ := mul_nonneg hε hσ.le
  -- generic MVT step for `log x - log (g + s ε x)`, `s = ±1`
  have step : ∀ s : ℝ, (∀ t ∈ Icc 0 τ, 0 < g + s * ε * x t) →
      ∃ c ∈ Ioo 0 τ, (log θ - log (g + s * ε * θ)) - (log σ - log (g + s * ε * σ))
        = (x' c / x c - s * ε * x' c / (g + s * ε * x c)) * τ := by
    intro s hpos
    have hD : ∀ t ∈ Icc 0 τ, HasDerivAt (fun t => log (x t) - log (g + s * ε * x t))
        (x' t / x t - s * ε * x' t / (g + s * ε * x t)) t := by
      intro t ht
      have h2 : HasDerivAt (fun t => g + s * ε * x t) (s * ε * x' t) t :=
        ((hd t ht).const_mul (s * ε)).const_add g
      exact ((hd t ht).log (hx t ht).1.ne').sub (h2.log (hpos t ht).ne')
    have hc : ContinuousOn (fun t => log (x t) - log (g + s * ε * x t)) (Icc 0 τ) :=
      fun t ht => (hD t ht).continuousAt.continuousWithinAt
    obtain ⟨c, hcm, hce⟩ := exists_hasDerivAt_eq_slope _ _ hτ hc
      fun t ht => hD t (Ioo_subset_Icc_self ht)
    refine ⟨c, hcm, ?_⟩
    rw [hce, h0, h1, sub_zero, div_mul_cancel₀ _ hτ.ne']
  have hL : log (θ / σ) = log θ - log σ := log_div hθ.ne' hσ.ne'
  constructor
  · obtain ⟨c, hcm, hce⟩ := step 1 fun t ht => by nlinarith [(hx t ht).1]
    have hc := Ioo_subset_Icc_self hcm
    obtain ⟨xp, -⟩ := hx c hc
    have hq : 0 < g + 1 * ε * x c := by nlinarith
    have hrate : x' c / x c - 1 * ε * x' c / (g + 1 * ε * x c) ≤ g := by
      have e : x' c / x c - 1 * ε * x' c / (g + 1 * ε * x c) = g * x' c / (x c * (g + 1 * ε * x c)) := by
        rw [div_sub_div _ _ xp.ne' hq.ne']; congr 1; ring
      rw [e, div_le_iff₀ (mul_pos xp hq)]
      have := hhi c hc
      nlinarith
    have hlog : log (g + 1 * ε * θ) - log (g + 1 * ε * σ) ≤ log (1 + ε * θ / g) := by
      rw [← log_div (by nlinarith) (by nlinarith)]
      apply log_le_log (div_pos (by nlinarith) (by nlinarith))
      rw [div_le_iff₀ (by nlinarith)]
      have e : (1 + ε * θ / g) * (g + 1 * ε * σ) = g + ε * θ + ε * σ * (1 + ε * θ / g) := by
        field_simp
      rw [e]; nlinarith [mul_nonneg hεσ0 (show 0 ≤ 1 + ε * θ / g by positivity)]
    rw [← sub_div, div_le_iff₀ hg, hL]
    nlinarith
  · obtain ⟨c, hcm, hce⟩ := step (-1) fun t ht => by nlinarith [(hx t ht).2]
    have hc := Ioo_subset_Icc_self hcm
    obtain ⟨xp, xle⟩ := hx c hc
    have hεx : ε * x c ≤ ε * θ := mul_le_mul_of_nonneg_left xle hε
    have hq : 0 < g + -1 * ε * x c := by nlinarith
    have hrate : g ≤ x' c / x c - -1 * ε * x' c / (g + -1 * ε * x c) := by
      have e : x' c / x c - -1 * ε * x' c / (g + -1 * ε * x c) = g * x' c / (x c * (g + -1 * ε * x c)) := by
        rw [div_sub_div _ _ xp.ne' hq.ne']; congr 1; ring
      rw [e, le_div_iff₀ (mul_pos xp hq)]
      have := hlo c hc
      nlinarith
    have hlog : log (g + -1 * ε * σ) - log (g + -1 * ε * θ) ≤ -log (1 - ε * θ / g) := by
      rw [← log_div (by nlinarith) (by nlinarith), ← log_inv]
      apply log_le_log (div_pos (by nlinarith) (by nlinarith))
      have h1g : 0 < 1 - ε * θ / g := by rw [sub_pos, div_lt_one hg]; exact hgap
      rw [div_le_iff₀ (by nlinarith), inv_mul_eq_div, le_div_iff₀ h1g]
      have : (g + -1 * ε * σ) * (1 - ε * θ / g) = (g + -1 * ε * σ) * (g - ε * θ) / g := by
        field_simp
      rw [this, div_le_iff₀ hg]
      nlinarith
    rw [← sub_div, le_div_iff₀ hg, hL]
    nlinarith

/-- `Escape` gives plateau lengths `log(θ/σ)/g + O(1)`, with the `O(1)` uniform in `σ`. -/
theorem escape_bounded {g ε θ σ τ : ℝ} (hε : 0 ≤ ε) (hgap : ε * θ < g) (h : Escape g ε θ σ τ) :
    |τ - log (θ / σ) / g| ≤ (log (1 + ε * θ / g) - log (1 - ε * θ / g)) / g := by
  obtain ⟨hτ, x, x', h0, h1, hall⟩ := h
  obtain ⟨lo, hi⟩ := sharp_escape_bounds hτ hε hgap (fun t ht => (hall t ht).1)
    (fun t ht => ⟨(hall t ht).2.1, (hall t ht).2.2.1⟩) h0 h1 (fun t ht => (hall t ht).2.2.2.1)
    (fun t ht => (hall t ht).2.2.2.2)
  have hθ : 0 < θ := h1 ▸ (hall τ (right_mem_Icc.mpr hτ.le)).2.1
  have hg : 0 < g := by nlinarith
  have hεθ : 0 ≤ ε * θ / g := div_nonneg (mul_nonneg hε hθ.le) hg.le
  have a1 : 0 ≤ log (1 + ε * θ / g) := log_nonneg (by linarith)
  have h1g : 0 < 1 - ε * θ / g := by rw [sub_pos, div_lt_one hg]; exact hgap
  have a2 : log (1 - ε * θ / g) ≤ 0 := log_nonpos h1g.le (by linarith)
  rw [abs_le, sub_div]
  constructor
  · have : 0 ≤ -log (1 - ε * θ / g) / g := div_nonneg (by linarith) hg.le
    rw [neg_div] at this; linarith
  · have : 0 ≤ log (1 + ε * θ / g) / g := div_nonneg a1 hg.le
    linarith

/-- **T3.4 (author decision Q5).** No `O(1)` is assumed: plateau lengths obeying the sharp escape
bounds have ratio `g₁/g₂` in the limit `σ₀ → 0`. -/
theorem timing_ratio_limit {a b : ℝ → ℝ} {θ g₁ g₂ ε₁ ε₂ : ℝ} (hθ : 0 < θ) (hε₁ : 0 ≤ ε₁)
    (hε₂ : 0 ≤ ε₂) (h₁ : ε₁ * θ < g₁) (h₂ : ε₂ * θ < g₂)
    (ha : ∀ σ ∈ Ioo 0 θ, Escape g₁ ε₁ θ σ (a σ)) (hb : ∀ σ ∈ Ioo 0 θ, Escape g₂ ε₂ θ σ (b σ)) :
    Tendsto (fun σ => b σ / a σ) (𝓝[>] 0) (𝓝 (g₁ / g₂)) := by
  have p₁ : 0 < g₁ := by nlinarith
  have p₂ : 0 < g₂ := by nlinarith
  set C₁ := (log (1 + ε₁ * θ / g₁) - log (1 - ε₁ * θ / g₁)) / g₁
  set C₂ := (log (1 + ε₂ * θ / g₂) - log (1 - ε₂ * θ / g₂)) / g₂
  refine timing_ratio_limit_of_bounded (C := max C₁ C₂) hθ p₁ p₂ (fun σ hσ => ?_) fun σ hσ => ?_
  · exact (escape_bounded hε₁ h₁ (ha σ hσ)).trans (le_max_left _ _)
  · exact (escape_bounded hε₂ h₂ (hb σ hσ)).trans (le_max_right _ _)

end FiveAxioms
