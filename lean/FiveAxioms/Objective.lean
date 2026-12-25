import FiveAxioms.Softmax
import FiveAxioms.StrongConvex
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The regularised readout objective: L5-L9, T1.1, T1.2, T2.1-T2.4 -/

open Finset Real Set
open scoped RealInnerProductSpace

namespace FiveAxioms

variable {κ ρ ι : Type*} [Fintype κ] [Fintype ρ] [Fintype ι]

/-- Logits as a continuous linear functional of the weights. -/
noncomputable def logitsL (φ : EuclideanSpace ℝ ρ) (k : κ) : Params κ ρ →L[ℝ] ℝ :=
  ∑ p, φ p • (EuclideanSpace.proj (k, p) : Params κ ρ →L[ℝ] ℝ)

omit [Fintype κ] in
theorem logitsL_apply (φ : EuclideanSpace ℝ ρ) (k : κ) (W : Params κ ρ) :
    logitsL φ k W = logits W φ k := by
  simp [logitsL, logits, mul_comm]

theorem logits_add (W V : Params κ ρ) (φ : EuclideanSpace ℝ ρ) (k : κ) :
    logits (W + V) φ k = logits W φ k + logits V φ k := by
  simp only [← logitsL_apply, map_add]

theorem logits_smul (c : ℝ) (W : Params κ ρ) (φ : EuclideanSpace ℝ ρ) (k : κ) :
    logits (c • W) φ k = c * logits W φ k := by
  simp only [← logitsL_apply, map_smul, smul_eq_mul]

theorem logits_sub (W V : Params κ ρ) (φ : EuclideanSpace ℝ ρ) (k : κ) :
    logits (W - V) φ k = logits W φ k - logits V φ k := by
  simp only [← logitsL_apply, map_sub]

theorem logits_sum {α : Type*} (s : Finset α) (W : α → Params κ ρ) (φ : EuclideanSpace ℝ ρ)
    (k : κ) : logits (∑ a ∈ s, W a) φ k = ∑ a ∈ s, logits (W a) φ k := by
  simp only [← logitsL_apply, map_sum]

omit [Fintype κ] in
theorem logits_sub_right (W : Params κ ρ) (φ ψ : EuclideanSpace ℝ ρ) (k : κ) :
    logits W (φ - ψ) k = logits W φ k - logits W ψ k := by
  simp [logits, mul_sub]

theorem inner_outer (r : κ → ℝ) (φ : EuclideanSpace ℝ ρ) (V : Params κ ρ) :
    ⟪outer r φ, V⟫ = ∑ k, r k * logits V φ k := by
  simp only [outer, logits, PiLp.inner_apply, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun k _ => sum_congr rfl fun p _ => ?_
  simp; ring

/-- **L9.** Operator norm is at most the Frobenius norm. -/
theorem sum_logits_sq_le (W : Params κ ρ) (φ : EuclideanSpace ℝ ρ) :
    ∑ k, logits W φ k ^ 2 ≤ (‖W‖ * ‖φ‖) ^ 2 := by
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fintype.sum_prod_type, sum_mul]
  exact sum_le_sum fun k _ => sum_mul_sq_le_sq_mul_sq _ _ _

theorem abs_logits_le (W : Params κ ρ) (φ : EuclideanSpace ℝ ρ) (k : κ) :
    |logits W φ k| ≤ ‖W‖ * ‖φ‖ := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  exact (single_le_sum (f := fun k => logits W φ k ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ k)).trans (sum_logits_sq_le W φ)

section Nonempty
variable [Nonempty κ]

/-- **L5.** Gradient of the cross-entropy: `(softmax (W φ) - target) ⊗ φ`. -/
theorem hasGradientAt_ce (W : Params κ ρ) (e : Example κ ρ) :
    HasGradientAt (fun W => ce W e) (ceGrad W e) W := by
  have hl : HasFDerivAt (fun W : Params κ ρ => logits W e.φ)
      (ContinuousLinearMap.pi fun k => logitsL e.φ k) W := by
    have := (ContinuousLinearMap.pi fun k => logitsL (κ := κ) e.φ k).hasFDerivAt (x := W)
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun V => ?_)
    ext k; simp [logitsL_apply]
  have h1 := (hasFDerivAt_lse (logits W e.φ)).comp W hl
  have h2 : HasFDerivAt (fun W : Params κ ρ => ∑ k, e.target k * logits W e.φ k)
      (∑ k, e.target k • logitsL e.φ k) W := by
    refine HasFDerivAt.fun_sum fun k _ => ?_
    have := ((logitsL e.φ k).hasFDerivAt (x := W)).const_mul (e.target k)
    simpa only [logitsL_apply] using this
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (h1.sub h2).congr_fderiv ?_
  ext V
  simp [ceGrad, inner_outer, logitsL_apply, sub_mul, sum_sub_distrib]

theorem hasGradientAt_sq (lam : ℝ) (W : Params κ ρ) :
    HasGradientAt (fun W : Params κ ρ => lam / 2 * ‖W‖ ^ 2) (lam • W) W := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (((hasStrictFDerivAt_norm_sq W).hasFDerivAt).const_mul (lam / 2)).congr_fderiv ?_
  ext V
  simp [inner_smul_left]; ring

theorem hasGradientAt_obj (w : ι → ℝ) (ex : ι → Example κ ρ) (lam : ℝ) (W : Params κ ρ) :
    HasGradientAt (obj w ex lam) (gradObj w ex lam W) W := by
  have h1 : HasFDerivAt (fun W => ∑ i, w i * ce W (ex i))
      (∑ i, w i • InnerProductSpace.toDual ℝ _ (ceGrad W (ex i))) W :=
    HasFDerivAt.fun_sum fun i _ => (hasGradientAt_ce W (ex i)).hasFDerivAt.const_mul (w i)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (h1.add (hasGradientAt_sq lam W).hasFDerivAt).congr_fderiv ?_
  ext V
  simp [gradObj, inner_add_left, sum_inner, inner_smul_left]

/-- Cross-entropy is convex in the weights. -/
theorem convexOn_ce (e : Example κ ρ) : ConvexOn ℝ univ fun W : Params κ ρ => ce W e := by
  refine ⟨convex_univ, fun W _ V _ a b ha hb hab => ?_⟩
  have h := convexOn_lse.2 (mem_univ (logits W e.φ)) (mem_univ (logits V e.φ)) ha hb hab
  have e1 : logits (a • W + b • V) e.φ = a • logits W e.φ + b • logits V e.φ := by
    ext k; simp [logits_add, logits_smul]
  simp only [ce, e1, smul_eq_mul] at h ⊢
  have e2 : ∑ k, e.target k * (a • logits W e.φ + b • logits V e.φ) k
      = a * ∑ k, e.target k * logits W e.φ k + b * ∑ k, e.target k * logits V e.φ k := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by simp; ring
  rw [e2]; linarith

/-- **L6.** The objective is `λ`-strongly convex. -/
theorem strongConvexOn_obj {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (ex : ι → Example κ ρ) (lam : ℝ) :
    StrongConvexOn univ lam (obj w ex lam : Params κ ρ → ℝ) := by
  rw [strongConvexOn_iff_convex]
  have : (fun W : Params κ ρ => obj w ex lam W - lam / 2 * ‖W‖ ^ 2)
      = fun W => ∑ i, w i * ce W (ex i) := by ext W; simp [obj]
  rw [this]
  refine ⟨convex_univ, fun W _ V _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h := mul_le_mul_of_nonneg_left
    ((convexOn_ce (ex i)).2 (mem_univ W) (mem_univ V) ha hb hab) (hw i)
  simp only [smul_eq_mul] at h
  linarith

/-- **T1.2 (λ ≥ 0).** Minimisers are exactly the zeros of the gradient: the moment condition. -/
theorem isMinOn_obj_iff {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (ex : ι → Example κ ρ) {lam : ℝ}
    (hl : 0 ≤ lam) (W : Params κ ρ) :
    IsMinOn (obj w ex lam) univ W ↔ gradObj w ex lam W = 0 := by
  constructor
  · intro h
    have h1 := (h.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero
      (hasGradientAt_obj w ex lam W).hasFDerivAt
    simpa using h1
  · intro h V _
    have h1 := strongConvex_first_order (strongConvexOn_obj hw ex lam)
      (hasGradientAt_obj w ex lam W) V
    rw [h, inner_zero_left] at h1
    have : 0 ≤ lam / 2 * ‖V - W‖ ^ 2 := by positivity
    show obj w ex lam W ≤ obj w ex lam V
    linarith

theorem ce_nonneg (W : Params κ ρ) {e : Example κ ρ} (h0 : ∀ k, 0 ≤ e.target k)
    (h1 : ∑ k, e.target k = 1) : 0 ≤ ce W e := by
  have : ∑ k, e.target k * logits W e.φ k ≤ ∑ k, e.target k * lse (logits W e.φ) :=
    sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (le_lse _ k) (h0 k)
  rw [← sum_mul, h1, one_mul] at this
  exact sub_nonneg.mpr this

/-- **L8 / T1.1.** The plateau readout exists and is unique. -/
theorem existsUnique_isMinOn_obj {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (ex : ι → Example κ ρ)
    (h0 : ∀ i k, 0 ≤ (ex i).target k) (h1 : ∀ i, ∑ k, (ex i).target k = 1)
    {lam : ℝ} (hl : 0 < lam) : ∃! W : Params κ ρ, IsMinOn (obj w ex lam) univ W := by
  have hcont : Continuous (obj w ex lam : Params κ ρ → ℝ) :=
    continuous_iff_continuousAt.mpr fun W =>
      (hasGradientAt_obj w ex lam W).hasFDerivAt.continuousAt
  have hlow : ∀ W : Params κ ρ, lam / 2 * ‖W‖ ^ 2 ≤ obj w ex lam W := fun W => by
    have : 0 ≤ ∑ i, w i * ce W (ex i) :=
      sum_nonneg fun i _ => mul_nonneg (hw i) (ce_nonneg W (h0 i) (h1 i))
    simp only [obj]; linarith
  have hco : Filter.Tendsto (obj w ex lam : Params κ ρ → ℝ) (Filter.cocompact _) Filter.atTop := by
    refine Filter.tendsto_atTop_mono hlow ?_
    exact ((Filter.tendsto_pow_atTop two_ne_zero).comp
      (tendsto_norm_cocompact_atTop (E := Params κ ρ))).const_mul_atTop (half_pos hl)
  obtain ⟨W, hW⟩ := hcont.exists_forall_le hco
  refine ⟨W, fun V _ => hW V, fun V hV => ?_⟩
  have h2 := quadratic_growth (strongConvexOn_obj hw ex lam) (mem_univ W) (mem_univ V)
    fun U _ => hW U
  have h3 : obj w ex lam V ≤ obj w ex lam W := hV (mem_univ W)
  have h4 : ‖V - W‖ ^ 2 ≤ 0 := by
    by_contra hc
    have := mul_pos (half_pos hl) (not_le.mp hc)
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
    (le_antisymm h4 (sq_nonneg _))))

/-- **T2.3.** Certificate for an arbitrary iterate. -/
theorem iterate_certificate {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (ex : ι → Example κ ρ) {lam : ℝ}
    (hl : 0 < lam) {Wopt : Params κ ρ} (hopt : IsMinOn (obj w ex lam) univ Wopt)
    (W : Params κ ρ) : ‖W - Wopt‖ ≤ ‖gradObj w ex lam W‖ / lam := by
  refine dist_minimizer_le hl (strongConvexOn_obj hw ex lam) (hasGradientAt_obj w ex lam W) ?_
  have := hasGradientAt_obj w ex lam Wopt
  rwa [(isMinOn_obj_iff hw ex hl.le Wopt).mp hopt] at this

/-- **Reweighting stability.** Both deletion conventions are instances. -/
theorem reweight_stability {w w' : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, 0 ≤ w' i)
    (ex : ι → Example κ ρ) {lam : ℝ} (hl : 0 < lam) {W W' : Params κ ρ}
    (h : IsMinOn (obj w ex lam) univ W) (h' : IsMinOn (obj w' ex lam) univ W') :
    ‖W - W'‖ ≤ ‖∑ i, (w' i - w i) • ceGrad W (ex i)‖ / lam := by
  have h1 := iterate_certificate hw' ex hl h' W
  have h2 := (isMinOn_obj_iff hw ex hl.le W).mp h
  have : gradObj w' ex lam W = ∑ i, (w' i - w i) • ceGrad W (ex i) := by
    rw [← sub_zero (gradObj w' ex lam W), ← h2]
    simp only [gradObj, add_sub_add_right_eq_sub, ← sum_sub_distrib, sub_smul]
  rwa [this] at h1

/-- **T2.4, trainer convention (E3).** Masking `d` with the normaliser fixed at `n`. -/
theorem certified_removal_masked [DecidableEq ι] (ex : ι → Example κ ρ) (d : Finset ι)
    {lam : ℝ} (hl : 0 < lam) {W W' : Params κ ρ}
    (h : IsMinOn (obj (maskedWeights ∅) ex lam) univ W)
    (h' : IsMinOn (obj (maskedWeights d) ex lam) univ W') :
    ‖W - W'‖ ≤ ‖∑ i ∈ d, ceGrad W (ex i)‖ / (lam * Fintype.card ι) := by
  have nn : ∀ (s : Finset ι) i, 0 ≤ maskedWeights s i := fun s i => by
    unfold maskedWeights; split_ifs <;> positivity
  have h1 := reweight_stability (nn ∅) (nn d) ex hl h h'
  have e : ∑ i, (maskedWeights d i - maskedWeights ∅ i) • ceGrad W (ex i)
      = (-(1 / (Fintype.card ι : ℝ))) • ∑ i ∈ d, ceGrad W (ex i) := by
    rw [smul_sum, ← sum_subset (Finset.subset_univ d)]
    · refine sum_congr rfl fun i hi => ?_
      simp [maskedWeights, hi]
    · intro i _ hi; simp [maskedWeights, hi]
  rw [e, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)] at h1
  calc _ ≤ _ := h1
    _ = _ := by rw [one_div, inv_mul_eq_div, div_div, mul_comm lam]

/-- **T2.4, renormalised convention.** Regularised per-example gradients, as in the runbook. -/
theorem certified_removal_mean [DecidableEq ι] (ex : ι → Example κ ρ) (d : Finset ι)
    (hd : d.card < Fintype.card ι) {lam : ℝ} (hl : 0 < lam) {W W' : Params κ ρ}
    (h : IsMinOn (obj (meanWeights univ) ex lam) univ W)
    (h' : IsMinOn (obj (meanWeights dᶜ) ex lam) univ W') :
    ‖W - W'‖ ≤ ‖∑ i ∈ d, (ceGrad W (ex i) + lam • W)‖ /
      (lam * (Fintype.card ι - d.card)) := by
  have nn : ∀ (s : Finset ι) i, 0 ≤ meanWeights s i := fun s i => by
    unfold meanWeights; split_ifs <;> positivity
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (Nat.zero_le _).trans_lt hd
  have hnm : (0 : ℝ) < Fintype.card ι - d.card := sub_pos.mpr (by exact_mod_cast hd)
  have h1 := iterate_certificate (nn dᶜ) ex hl h' W
  have h2 := (isMinOn_obj_iff (nn _) ex hl.le W).mp h
  have c1 : ((dᶜ).card : ℝ) = Fintype.card ι - d.card := by
    rw [card_compl, Nat.cast_sub hd.le]
  have s1 : ∑ i, meanWeights (univ : Finset ι) i • ceGrad W (ex i)
      = (1 / (Fintype.card ι : ℝ)) • ∑ i, ceGrad W (ex i) := by
    rw [smul_sum]; exact sum_congr rfl fun i _ => by simp [meanWeights]
  have s2 : ∑ i, meanWeights dᶜ i • ceGrad W (ex i)
      = (1 / ((Fintype.card ι : ℝ) - d.card)) • ∑ i ∈ dᶜ, ceGrad W (ex i) := by
    rw [smul_sum, ← sum_subset (Finset.subset_univ dᶜ)]
    · refine sum_congr rfl fun i hi => ?_
      simp only [meanWeights, hi, if_true, c1]
    · intro i _ hi; simp only [meanWeights, hi, if_false, zero_smul]
  have s3 : ∑ i, ceGrad W (ex i) = -((Fintype.card ι : ℝ) * lam) • W := by
    rw [gradObj, s1, add_eq_zero_iff_eq_neg] at h2
    calc _ = (Fintype.card ι : ℝ) • ((1 / (Fintype.card ι : ℝ)) • ∑ i, ceGrad W (ex i)) := by
          rw [smul_smul, mul_one_div_cancel hn.ne', one_smul]
      _ = _ := by rw [h2, smul_neg, smul_smul, neg_smul]
  have s4 : ∑ i ∈ dᶜ, ceGrad W (ex i)
      = -((Fintype.card ι : ℝ) * lam) • W - ∑ i ∈ d, ceGrad W (ex i) := by
    rw [← s3, ← sum_add_sum_compl d]; abel
  have e : gradObj (meanWeights dᶜ) ex lam W
      = -(1 / ((Fintype.card ι : ℝ) - d.card)) • ∑ i ∈ d, (ceGrad W (ex i) + lam • W) := by
    rw [gradObj, s2, s4, sum_add_distrib, sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
    have : lam • W = (1 / ((Fintype.card ι : ℝ) - d.card)) •
        ((((Fintype.card ι : ℝ) - d.card) * lam) • W) := by
      rw [smul_smul, ← mul_assoc, one_div_mul_cancel hnm.ne', one_mul]
    conv_lhs => rw [this]
    module
  rw [e, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)] at h1
  calc _ ≤ _ := h1
    _ = _ := by rw [one_div, inv_mul_eq_div, div_div, mul_comm lam]

omit [Nonempty κ] in
/-- **T2.1.** Representer identity with explicit remainder, valid at every iterate. -/
theorem representer_any_iterate (w : ι → ℝ) (ex : ι → Example κ ρ) {lam : ℝ} (hl : lam ≠ 0)
    (W : Params κ ρ) :
    W = (1 / lam) • ∑ i, w i •
        outer (fun k => (ex i).target k - softmax (logits W (ex i).φ) k) (ex i).φ
      + (1 / lam) • gradObj w ex lam W := by
  have e : ∀ i, outer (fun k => (ex i).target k - softmax (logits W (ex i).φ) k) (ex i).φ
      = -ceGrad W (ex i) := fun i => by
    ext kp; simp [outer, ceGrad]; ring
  simp only [e, smul_neg, sum_neg_distrib]
  rw [gradObj, smul_add, neg_add_cancel_left, smul_smul, one_div_mul_cancel hl, one_smul]

omit [Nonempty κ] in
/-- **T2.2.** Per-example split of any logit, with residual controlled by the gradient. -/
theorem logit_decomposition (w : ι → ℝ) (ex : ι → Example κ ρ) {lam : ℝ} (hl : 0 < lam)
    (W : Params κ ρ) (φ : EuclideanSpace ℝ ρ) (k : κ) :
    |logits W φ k - ∑ i, w i / lam * logits
        (outer (fun k => (ex i).target k - softmax (logits W (ex i).φ) k) (ex i).φ) φ k|
      ≤ ‖gradObj w ex lam W‖ * ‖φ‖ / lam := by
  have h := congrArg (fun V => logits V φ k) (representer_any_iterate w ex hl.ne' W)
  simp only [logits_add, logits_smul, logits_sum, mul_sum] at h
  rw [h]
  have e : ∀ i, 1 / lam * (w i * logits (outer (fun k => (ex i).target k -
        softmax (logits W (ex i).φ) k) (ex i).φ) φ k)
      = w i / lam * logits (outer (fun k => (ex i).target k -
        softmax (logits W (ex i).φ) k) (ex i).φ) φ k := fun i => by ring
  simp only [e, add_sub_cancel_left]
  rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / lam), one_div, inv_mul_eq_div]
  gcongr
  exact abs_logits_le _ _ _

/-- **T7.1 (Euclidean feature norm).** Total error of the theory's prediction. -/
theorem breakdown_bound (w : ι → ℝ) (ex : ι → Example κ ρ) {lam δ : ℝ} (hl : 0 < lam)
    (W : Params κ ρ) (φtrue φ : EuclideanSpace ℝ ρ) {net : κ → ℝ}
    (hnet : ∀ k, |net k - logits W φtrue k| ≤ δ) :
    ∑ k, |softmax net k - softmax (fun k => ∑ i, w i / lam * logits
        (outer (fun k => (ex i).target k - softmax (logits W (ex i).φ) k) (ex i).φ) φ k) k|
      ≤ 2 * (δ + ‖gradObj w ex lam W‖ * ‖φ‖ / lam) + 2 * (‖W‖ * ‖φtrue - φ‖) := by
  refine (softmax_l1_lipschitz (c := δ + ‖W‖ * ‖φtrue - φ‖ + ‖gradObj w ex lam W‖ * ‖φ‖ / lam)
    fun k => ?_).trans (by linarith)
  have h1 := hnet k
  have h2 := abs_logits_le W (φtrue - φ) k
  rw [logits_sub_right] at h2
  have h3 := logit_decomposition w ex hl W φ k
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

end Nonempty
end FiveAxioms

namespace FiveAxioms

/-- **A2 is checkable.** If on every plateau step the gradient of the regularised objective over the
active features is at most `λ δ₂`, A2 holds with tolerance `δ₂` (T2.3). -/
theorem a2_of_certificate {κ ρ ι Ctx Doc Feat : Type*} [Fintype κ] [Fintype ρ] [Fintype ι]
    [Nonempty κ] {R : Run κ ρ ι Ctx Doc Feat} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {ctx : ι → Ctx}
    {target : ι → κ → ℝ} (h0 : ∀ i k, 0 ≤ target i k) (h1 : ∀ i, ∑ k, target i k = 1)
    {lam δ₂ : ℝ} (hl : 0 < lam)
    (hcert : ∀ t, R.onPlateau t →
      ‖gradObj w (fun i => ⟨R.Φ (R.stage t) (ctx i), target i⟩) lam (R.W t)‖ ≤ lam * δ₂) :
    A2PlateauOptimality R w ctx target lam δ₂ := by
  refine ⟨fun t ht => ?_⟩
  obtain ⟨Wst, hst, -⟩ := existsUnique_isMinOn_obj hw
    (fun i => (⟨R.Φ (R.stage t) (ctx i), target i⟩ : Example κ ρ)) (fun i k => h0 i k) h1 hl
  refine ⟨Wst, hst, (iterate_certificate hw _ hl hst (R.W t)).trans ?_⟩
  rw [div_le_iff₀ hl, mul_comm]; exact hcert t ht

end FiveAxioms
