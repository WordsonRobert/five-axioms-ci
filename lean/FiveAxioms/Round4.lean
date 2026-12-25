import FiveAxioms.Round3
import FiveAxioms.Influence
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Round-4 proofs. Statements: `WIP/Challenge2.lean`; verbatim check: `Round4Check.lean`. -/

open Finset Real Filter Topology
open scoped RealInnerProductSpace

namespace Proved2
open FiveAxioms

/-- L11 -/
theorem lse_hessian_lipschitz {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] {z z' : κ → ℝ} {c : ℝ}
    (h : ∀ i, |z i - z' i| ≤ c) :
    ∑ i, ∑ j, |((if i = j then softmax z i else 0) - softmax z i * softmax z j) -
      ((if i = j then softmax z' i else 0) - softmax z' i * softmax z' j)| ≤ 6 * c := by
  have hl := softmax_l1_lipschitz h
  have hs := sum_softmax z
  have hs' := sum_softmax z'
  have p := softmax_pos z
  have p' := softmax_pos z'
  set s := softmax z
  set s' := softmax z'
  have key : ∀ i j, |((if i = j then s i else 0) - s i * s j) - ((if i = j then s' i else 0) - s' i * s' j)|
      ≤ (if i = j then |s i - s' i| else 0) + (|s i - s' i| * s j + s' i * |s j - s' j|) := by
    intro i j
    have e : ((if i = j then s i else 0) - s i * s j) - ((if i = j then s' i else 0) - s' i * s' j)
        = (if i = j then s i - s' i else 0) - ((s i - s' i) * s j + s' i * (s j - s' j)) := by
      split_ifs <;> ring
    rw [e]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · split_ifs <;> simp
    · refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_mul, abs_of_pos (p j), abs_of_pos (p' i)]
  calc _ ≤ ∑ i, ∑ j, ((if i = j then |s i - s' i| else 0) + (|s i - s' i| * s j + s' i * |s j - s' j|)) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => key i j
    _ = ∑ i, |s i - s' i| + ∑ i, |s i - s' i| + ∑ j, |s j - s' j| := by
        simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← mul_sum, ← sum_mul, hs, hs', mul_one, one_mul]
        ring
    _ ≤ 6 * c := by linarith

/-- A3 consequence (H9). -/
theorem entered_of_accGain {κ ρ ι Ctx Doc Feat : Type*} [Fintype κ] [Fintype ρ] [Fintype ι]
    {R : Run κ ρ ι Ctx Doc Feat} {θ σ₀ C : ℝ} (hA3 : A3AccumulatedGain R θ σ₀ C) {k : ℕ} {f : Feat}
    (h : Real.log (θ / σ₀) + C < accGain R (k + 1) f) : ∃ j ≤ k, R.next j = f := by
  by_contra hne
  push Not at hne
  exact absurd (hA3.none_early k f hne) (not_le.mpr h)

/-- A3 consequence (H5–H8). -/
theorem greedy_order {κ ρ ι Ctx Doc Feat : Type*} [Fintype κ] [Fintype ρ] [Fintype ι]
    {R : Run κ ρ ι Ctx Doc Feat} {θ σ₀ C : ℝ} (hA3 : A3AccumulatedGain R θ σ₀ C) {g : Feat → ℝ}
    (hg : ∀ j f, R.gainAt j f = g f) (hpos : ∀ f, 0 < g f) (h0 : R.esc 0 = 0) {j k : ℕ} (hjk : j < k) :
    g (R.next k) * (Real.log (θ / σ₀) - C) ≤ g (R.next j) * (Real.log (θ / σ₀) + C) := by
  have hf : ∀ i ≤ j, R.next i ≠ R.next k := fun i hi => hA3.fresh k i (lt_of_le_of_lt hi hjk)
  have a := hA3.none_early j (R.next k) hf
  have b := (abs_le.mp (hA3.enters j)).1
  rw [accGain_const hg, h0, sub_zero] at a b
  have gk := hpos (R.next k)
  have gj := hpos (R.next j)
  nlinarith [mul_le_mul_of_nonneg_left a gj.le, mul_le_mul_of_nonneg_left (by linarith : Real.log (θ / σ₀) - C ≤
    g (R.next j) * R.esc (j + 1)) gk.le]

/-- T2.5 -/
theorem two_sided_removal_interval {κ ρ : Type*} [Fintype κ] [Fintype ρ]
    {F g : Params κ ρ → Params κ ρ} {H : Params κ ρ → Params κ ρ →L[ℝ] Params κ ρ} {L μ D : ℝ}
    (hμ : 0 < μ) (hL0 : 0 ≤ L) (hF : ∀ x, HasFDerivAt F (H x) x) (hL : ∀ x y, ‖H x - H y‖ ≤ L * ‖x - y‖)
    {θ₀ θ₁ u : Params κ ρ} (hA : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪H θ₀ v, v⟫) (h₀ : F θ₀ = 0) (h₁ : F θ₁ = g θ₁)
    (hu : H θ₀ u = g θ₁) (hD : ‖θ₁ - θ₀‖ ≤ D) (φ : EuclideanSpace ℝ ρ) (k : κ) :
    logits u φ k - ‖φ‖ * (L / (2 * μ) * D ^ 2) ≤ logits θ₁ φ k - logits θ₀ φ k ∧
      logits θ₁ φ k - logits θ₀ φ k ≤ logits u φ k + ‖φ‖ * (L / (2 * μ) * D ^ 2) := by
  have e := influence_error hμ hF hL hA h₀ h₁ hu
  have hsq : ‖θ₁ - θ₀‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hD 2
  have e2 : ‖(θ₁ - θ₀) - u‖ ≤ L / (2 * μ) * D ^ 2 :=
    e.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
  have hb := abs_logits_le ((θ₁ - θ₀) - u) φ k
  rw [logits_sub, logits_sub] at hb
  have hb2 : |logits θ₁ φ k - logits θ₀ φ k - logits u φ k| ≤ ‖φ‖ * (L / (2 * μ) * D ^ 2) := by
    calc _ ≤ ‖(θ₁ - θ₀) - u‖ * ‖φ‖ := hb
      _ ≤ (L / (2 * μ) * D ^ 2) * ‖φ‖ := mul_le_mul_of_nonneg_right e2 (norm_nonneg _)
      _ = _ := by ring
  constructor <;> linarith [(abs_le.mp hb2).1, (abs_le.mp hb2).2]

/-- T1.4 -/
theorem bounded_dictionary_underconfident {κ ρ : Type*} [Fintype κ] [Fintype ρ]
    (hK : 2 ≤ Fintype.card κ) (W : Params κ ρ) (φ : ℕ → EuclideanSpace ℝ ρ) {B : ℝ}
    (hB : ∀ N, ‖φ N‖ ≤ B) (j : κ) {α Q : ℝ} (hα : 0 < α) (hQ : 0 ≤ Q) (hQ1 : Q < 1) (N : ℕ)
    (hN : α * (1 / (1 + (Fintype.card κ - 1) * exp (-2 * ‖W‖ * B)) - Q) /
      (1 - 1 / (1 + (Fintype.card κ - 1) * exp (-2 * ‖W‖ * B))) < N) :
    (softmax (logits W (φ N)) j - Q) / (1 - Q) < N / (N + α) := by
  classical
  have : Nonempty κ := ⟨j⟩
  set A := ((Fintype.card κ : ℝ) - 1) * exp (-2 * ‖W‖ * B) with hAdef
  have hK' : (1 : ℝ) ≤ (Fintype.card κ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card κ := by exact_mod_cast hK
    linarith
  have hA : 0 < A := mul_pos (by linarith) (exp_pos _)
  set z := logits W (φ N)
  have hz : ∀ k, |z k| ≤ ‖W‖ * B := fun k =>
    (abs_logits_le W (φ N) k).trans (mul_le_mul_of_nonneg_left (hB N) (norm_nonneg _))
  -- softmax z j ≤ 1/(1 + A)
  have hq : softmax z j * (1 + A) ≤ 1 := by
    have hP := partition_pos z
    have hlow : ∀ k ∈ univ.erase j, exp (z j) * exp (-2 * ‖W‖ * B) ≤ exp (z k) := by
      intro k _
      rw [← exp_add]
      exact exp_le_exp.mpr (by linarith [(abs_le.mp (hz j)).2, (abs_le.mp (hz k)).1])
    have hsum := card_nsmul_le_sum (univ.erase j) (fun k => exp (z k)) _ hlow
    rw [card_erase_of_mem (mem_univ j), card_univ, nsmul_eq_mul, Nat.cast_sub (by omega)] at hsum
    have hsplit : partition z = exp (z j) + ∑ k ∈ univ.erase j, exp (z k) := by
      rw [partition]; exact (add_sum_erase _ _ (mem_univ j)).symm
    unfold softmax
    rw [div_mul_eq_mul_div, div_le_one hP, hsplit]
    have : exp (z j) * A = ((Fintype.card κ : ℝ) - 1) * (exp (z j) * exp (-2 * ‖W‖ * B)) := by
      rw [hAdef]; ring
    simp only [Nat.cast_one] at hsum
    nlinarith
  have h1A : 0 < 1 - 1 / (1 + A) := by
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hN' := (div_lt_iff₀ h1A).mp hN
  have hqbar : softmax z j ≤ 1 / (1 + A) := by rw [le_div_iff₀ (by linarith)]; exact hq
  have hNa : (0 : ℝ) < N + α := by positivity
  rw [div_lt_div_iff₀ (by linarith) hNa]
  nlinarith [mul_le_mul_of_nonneg_right hqbar hNa.le]

/-- T5.2 (Zipf curve) -/
theorem zipf_memorisation_curve {K b lam A s r r' : ℝ} (hK : 1 ≤ K) (hl : 0 < lam) (hA : 0 < A)
    (hs : 0 < s) (hr : 0 < r) (hrr : r ≤ r') :
    1 / K * exp ((1 - 1 / K) * (A * r' ^ (-s)) * b ^ 2 / (4 * (A * r' ^ (-s)) * b ^ 2 + 2 * lam)) ≤
      1 / K * exp ((1 - 1 / K) * (A * r ^ (-s)) * b ^ 2 / (4 * (A * r ^ (-s)) * b ^ 2 + 2 * lam)) := by
  have hx : A * r' ^ (-s) ≤ A * r ^ (-s) :=
    mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hr hrr (by linarith)) hA.le
  have hx0 : 0 ≤ A * r' ^ (-s) := mul_nonneg hA.le (rpow_nonneg (by linarith) _)
  have hc : 0 ≤ 1 - 1 / K := by rw [sub_nonneg, div_le_one (by linarith)]; exact hK
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  set x := A * r' ^ (-s); set x' := A * r ^ (-s)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hb2 := sq_nonneg b
  nlinarith [mul_le_mul_of_nonneg_left hx (mul_nonneg (mul_nonneg hc hb2) hl.le)]

/-- one step of T8 -/
theorem contraction_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : E → E} {μ L η : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hη : 0 < η) (hη2 : η ≤ 2 / (μ + L))
    (hcoc : ∀ x y, μ * L / (μ + L) * ‖x - y‖ ^ 2 + 1 / (μ + L) * ‖G x - G y‖ ^ 2 ≤ ⟪G x - G y, x - y⟫)
    (x y : E) : ‖(x - η • G x) - (y - η • G y)‖ ≤ (1 - η * μ) * ‖x - y‖ := by
  set S := μ + L with hS
  have hS0 : 0 < S := by linarith
  have hηS : η * S ≤ 2 := by rw [le_div_iff₀ hS0] at hη2; linarith
  have hημ : η * μ ≤ 1 := by nlinarith
  set d := ‖x - y‖; set a := ‖G x - G y‖; set ip := ⟪G x - G y, x - y⟫
  have h2 : μ * L * d ^ 2 + a ^ 2 ≤ S * ip := by
    have h := hcoc x y
    calc μ * L * d ^ 2 + a ^ 2 = S * (μ * L / S * d ^ 2 + 1 / S * a ^ 2) := by field_simp
      _ ≤ S * ip := mul_le_mul_of_nonneg_left h hS0.le
  have hip : ip ≤ a * d := by
    rw [mul_comm]; exact (real_inner_le_norm _ _).trans (by rw [mul_comm])
  have hd0 : 0 ≤ d := norm_nonneg _
  have ha0 : 0 ≤ a := norm_nonneg _
  have hamu : μ * d ≤ a := by
    by_contra hc
    push Not at hc
    have h3 : S * ip ≤ S * (a * d) := mul_le_mul_of_nonneg_left hip hS0.le
    have h4 : 0 < (μ * d - a) * (L * d - a) :=
      mul_pos (by linarith) (by nlinarith [mul_le_mul_of_nonneg_right hμL hd0])
    rw [hS] at h3 h2
    nlinarith
  have ha2 : μ ^ 2 * d ^ 2 ≤ a ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hamu 2
  have e : (x - η • G x) - (y - η • G y) = (x - y) - η • (G x - G y) := by
    rw [smul_sub]; abel
  have hsq : ‖(x - η • G x) - (y - η • G y)‖ ^ 2 ≤ ((1 - η * μ) * d) ^ 2 := by
    rw [e, norm_sub_sq_real, norm_smul, inner_smul_right, real_inner_comm, Real.norm_of_nonneg hη.le]
    have k1 := mul_nonneg hη.le (by linarith : (0 : ℝ) ≤ S * ip - μ * L * d ^ 2 - a ^ 2)
    have k2 := mul_nonneg (mul_nonneg hη.le (by linarith : (0 : ℝ) ≤ 2 - η * S))
      (by linarith : (0 : ℝ) ≤ a ^ 2 - μ ^ 2 * d ^ 2)
    have : S * ((d ^ 2 - 2 * (η * ip) + (η * a) ^ 2)) ≤ S * ((1 - η * μ) * d) ^ 2 := by
      rw [hS] at k1 k2 ⊢; nlinarith
    exact le_of_mul_le_mul_left this hS0
  exact pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (by linarith) hd0) two_ne_zero |>.mp hsq

/-- T8 -/
theorem sgd_synchronous_contraction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : ℕ → E → E} {μ L η : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hη : 0 < η) (hη2 : η ≤ 2 / (μ + L))
    (hcoc : ∀ t x y, μ * L / (μ + L) * ‖x - y‖ ^ 2 + 1 / (μ + L) * ‖F t x - F t y‖ ^ 2 ≤ ⟪F t x - F t y, x - y⟫)
    (x y : ℕ → E) (hx : ∀ t, x (t + 1) = x t - η • F t (x t)) (hy : ∀ t, y (t + 1) = y t - η • F t (y t))
    (t : ℕ) : ‖x t - y t‖ ≤ (1 - η * μ) ^ t * ‖x 0 - y 0‖ := by
  have hημ : 0 ≤ 1 - η * μ := by
    have hS0 : 0 < μ + L := by linarith
    rw [le_div_iff₀ hS0] at hη2; nlinarith
  induction t with
  | zero => simp
  | succ t ih =>
    rw [hx, hy]
    calc _ ≤ (1 - η * μ) * ‖x t - y t‖ := contraction_step hμ hμL hη hη2 (hcoc t) _ _
      _ ≤ (1 - η * μ) * ((1 - η * μ) ^ t * ‖x 0 - y 0‖) := mul_le_mul_of_nonneg_left ih hημ
      _ = _ := by ring

/-- T8 (mean square) -/
theorem sgd_coupled_mean_sq {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype P]
    {F : P → ℕ → E → E} {μ L η : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hη : 0 < η) (hη2 : η ≤ 2 / (μ + L))
    (hcoc : ∀ p t x y, μ * L / (μ + L) * ‖x - y‖ ^ 2 + 1 / (μ + L) * ‖F p t x - F p t y‖ ^ 2 ≤
      ⟪F p t x - F p t y, x - y⟫)
    (x y : P → ℕ → E) (hx : ∀ p t, x p (t + 1) = x p t - η • F p t (x p t))
    (hy : ∀ p t, y p (t + 1) = y p t - η • F p t (y p t)) (t : ℕ) :
    ∑ p, ‖x p t - y p t‖ ^ 2 ≤ (1 - η * μ) ^ (2 * t) * ∑ p, ‖x p 0 - y p 0‖ ^ 2 := by
  rw [mul_sum]
  refine sum_le_sum fun p _ => ?_
  have h := sgd_synchronous_contraction hμ hμL hη hη2 (hcoc p) (x p) (y p) (hx p) (hy p) t
  calc ‖x p t - y p t‖ ^ 2 ≤ ((1 - η * μ) ^ t * ‖x p 0 - y p 0‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := by ring

section NDL
variable {n : ℕ} {κ : Type*} [DecidableEq κ]

/-- closed form of the second-layer attention output -/
theorem ndl_out_eq (prev x : Fin n → κ) (s k : κ) (β : ℝ) :
    ∑ t, softmax (fun t' => β * (if prev t' = s then 1 else 0)) t * (if x t = k then 1 else 0) =
      (exp β * (univ.filter fun t => prev t = s ∧ x t = k).card +
        (univ.filter fun t => ¬ prev t = s ∧ x t = k).card) /
      (exp β * (univ.filter fun t => prev t = s).card + (univ.filter fun t => ¬ prev t = s).card) := by
  have he : ∀ t, exp (β * (if prev t = s then 1 else 0)) = if prev t = s then exp β else 1 := fun t => by
    split_ifs <;> simp
  have hP : partition (fun t' => β * (if prev t' = s then (1 : ℝ) else 0)) =
      exp β * (univ.filter fun t => prev t = s).card + (univ.filter fun t => ¬ prev t = s).card := by
    simp only [partition, he, sum_ite, sum_const, nsmul_eq_mul, mul_one]; ring
  simp only [softmax, hP, div_mul_eq_mul_div, ← sum_div, he]
  congr 1
  have : ∀ t, (if prev t = s then exp β else 1) * (if x t = k then (1 : ℝ) else 0) =
      if prev t = s ∧ x t = k then exp β else if ¬ prev t = s ∧ x t = k then 1 else 0 := fun t => by
    by_cases h1 : prev t = s <;> by_cases h2 : x t = k <;> simp [h1, h2]
  simp only [this, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
  rw [filter_filter]
  have : (univ.filter fun t => ¬(prev t = s ∧ x t = k) ∧ ¬prev t = s ∧ x t = k) =
      univ.filter fun t => ¬prev t = s ∧ x t = k := by
    ext t; simp only [mem_filter, mem_univ, true_and]; tauto
  rw [this]; ring

/-- T6.1 (rate) -/
theorem ndl_attention_rate (prev x : Fin n → κ) (s k : κ)
    (hs : ∃ t, prev t = s) {β : ℝ} (hβ : 0 ≤ β) :
    |∑ t, softmax (fun t' => β * (if prev t' = s then 1 else 0)) t * (if x t = k then 1 else 0) -
        ((univ.filter fun t => prev t = s ∧ x t = k).card : ℝ) / (univ.filter fun t => prev t = s).card| ≤
      n * exp (-β) / (univ.filter fun t => prev t = s).card := by
  rw [ndl_out_eq]
  obtain ⟨t₀, ht₀⟩ := hs
  have hN' : 0 < (univ.filter fun t => prev t = s).card := card_pos.mpr ⟨t₀, by simp [ht₀]⟩
  have hcN' : (univ.filter fun t => prev t = s ∧ x t = k).card ≤ (univ.filter fun t => prev t = s).card :=
    card_le_card fun t ht => by simp only [mem_filter, mem_univ, true_and] at ht ⊢; exact ht.1
  have heD' : (univ.filter fun t => ¬ prev t = s ∧ x t = k).card ≤ (univ.filter fun t => ¬ prev t = s).card :=
    card_le_card fun t ht => by simp only [mem_filter, mem_univ, true_and] at ht ⊢; exact ht.1
  have hND' := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun t => prev t = s)
  simp only [card_univ, Fintype.card_fin] at hND'
  set N : ℝ := ((univ.filter fun t => prev t = s).card : ℝ)
  set D : ℝ := ((univ.filter fun t => ¬ prev t = s).card : ℝ)
  set c : ℝ := ((univ.filter fun t => prev t = s ∧ x t = k).card : ℝ)
  set e : ℝ := ((univ.filter fun t => ¬ prev t = s ∧ x t = k).card : ℝ)
  have hN : 1 ≤ N := Nat.one_le_cast.mpr hN'
  have hcN : c ≤ N := Nat.cast_le.mpr hcN'
  have heD : e ≤ D := Nat.cast_le.mpr heD'
  have hND : N + D = n := by simp only [N, D]; exact_mod_cast hND'
  have hc0 : 0 ≤ c := by positivity
  have he0 : 0 ≤ e := by positivity
  have hD0 : 0 ≤ D := by positivity
  have hE : 0 < exp β := exp_pos β
  have hE1 : 1 ≤ exp β := one_le_exp hβ
  have hden : 0 < exp β * N + D := by positivity
  have hdiff : (exp β * c + e) / (exp β * N + D) - c / N = (N * e - c * D) / (N * (exp β * N + D)) := by
    field_simp; ring
  rw [hdiff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < N * (exp β * N + D)), exp_neg,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have habs : |N * e - c * D| ≤ N * D := by
    rw [abs_le]; constructor <;> nlinarith [mul_nonneg hc0 hD0, mul_nonneg (by linarith : (0:ℝ) ≤ N) he0]
  have hDn : D ≤ n := by linarith
  calc |N * e - c * D| * N ≤ (N * D) * N := mul_le_mul_of_nonneg_right habs (by linarith)
    _ ≤ (n * (exp β)⁻¹) * (N * (exp β * N + D)) := by
        rw [show (n : ℝ) * (exp β)⁻¹ * (N * (exp β * N + D)) = n * N * N + n * N * D * (exp β)⁻¹ by
          field_simp]
        have : 0 ≤ n * N * D * (exp β)⁻¹ := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hDn (by positivity : (0:ℝ) ≤ N * N)]

/-- T6.1 -/
theorem ndl_attention_limit (prev x : Fin n → κ) (s k : κ) (hs : ∃ t, prev t = s) :
    Tendsto (fun β : ℝ => ∑ t, softmax (fun t' => β * (if prev t' = s then 1 else 0)) t *
        (if x t = k then 1 else 0)) atTop
      (𝓝 (((univ.filter fun t => prev t = s ∧ x t = k).card : ℝ) / (univ.filter fun t => prev t = s).card)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : Tendsto (fun β : ℝ => n * exp (-β) / (univ.filter fun t => prev t = s).card) atTop (𝓝 0) := by
    have := (tendsto_exp_neg_atTop_nhds_zero.const_mul (n : ℝ)).div_const
      ((univ.filter fun t => prev t = s).card : ℝ)
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
  filter_upwards [eventually_ge_atTop 0] with β hβ
  rw [Real.norm_eq_abs]
  exact ndl_attention_rate prev x s k hs hβ

end NDL

section UniqueKey
variable {κ ρ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ] [Fintype ι] [DecidableEq ι]

/-- replace the `pk` column of `W` by `v` -/
noncomputable def repl (W : Params κ ρ) (pk : ρ) (v : κ → ℝ) : Params κ ρ :=
  WithLp.toLp 2 fun kp : κ × ρ => if kp.2 = pk then v kp.1 else W kp

theorem logits_repl_of_zero (W : Params κ ρ) (pk : ρ) (v : κ → ℝ) {φ : EuclideanSpace ℝ ρ} (hφ : φ pk = 0)
    (k : κ) : logits (repl W pk v) φ k = logits W φ k := by
  simp only [logits, repl]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p = pk
  · subst hp; simp [hφ]
  · simp [hp]

theorem logits_single (W : Params κ ρ) (pk : ρ) (b : ℝ) (k : κ) :
    logits W (EuclideanSpace.single pk b) k = W (k, pk) * b := by
  simp [logits, PiLp.single_apply]

theorem repl_apply (W : Params κ ρ) (pk : ρ) (v : κ → ℝ) (k : κ) : repl W pk v (k, pk) = v k := by
  simp [repl]

theorem norm_sq_repl (W : Params κ ρ) (pk : ρ) (v : κ → ℝ) :
    ‖repl W pk v‖ ^ 2 = ‖W‖ ^ 2 - ∑ k, W (k, pk) ^ 2 + ∑ k, v k ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  have : ∀ k, ∑ p, repl W pk v (k, p) ^ 2 = ∑ p, W (k, p) ^ 2 + (v k ^ 2 - W (k, pk) ^ 2) := by
    intro k
    have e : ∀ p, repl W pk v (k, p) ^ 2 = W (k, p) ^ 2 + if p = pk then v k ^ 2 - W (k, pk) ^ 2 else 0 := by
      intro p
      by_cases hp : p = pk
      · subst hp; simp [repl]
      · simp [repl, hp]
    simp only [e, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  simp only [this, sum_add_distrib, sum_sub_distrib]
  ring

theorem ce_congr {W V : Params κ ρ} {e : Example κ ρ} (h : ∀ k, logits W e.φ k = logits V e.φ k) :
    ce W e = ce V e := by
  have : logits W e.φ = logits V e.φ := funext h
  simp only [ce, this]

/-- loss of a unique-key example as a function of the key column -/
noncomputable def gKey (b : ℝ) (y : κ) (u : κ → ℝ) : ℝ := lse (fun k => u k * b) - u y * b

theorem ce_key (W : Params κ ρ) (pk : ρ) (b : ℝ) (y : κ) {e : Example κ ρ}
    (he : e.φ = EuclideanSpace.single pk b ∧ e.target = fun k => if k = y then 1 else 0) :
    ce W e = gKey b y (fun k => W (k, pk)) := by
  simp only [ce, gKey, he.1, he.2, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  simp only [logits_single]
  have : logits W (EuclideanSpace.single pk b) = fun k => W (k, pk) * b := funext fun k => logits_single W pk b k
  rw [this]


theorem gKey_zero [Nonempty κ] (b : ℝ) (y : κ) : gKey b y (fun _ : κ => 0) = Real.log (Fintype.card κ) := by
  simp [gKey, lse, partition]

theorem zero_col_fun (ex : ι → Example κ ρ) (d : Finset ι) (pk : ρ)
    (hoff : ∀ i ∉ d, (ex i).φ pk = 0) {lam : ℝ} (hl : 0 < lam) {W' : Params κ ρ}
    (h' : IsMinOn (obj (maskedWeights d) ex lam) Set.univ W') : (fun k => W' (k, pk)) = fun _ => 0 := by
  have hopt : obj (maskedWeights d) ex lam W' ≤ obj (maskedWeights d) ex lam (repl W' pk (fun _ => 0)) :=
    h' (Set.mem_univ _)
  simp only [obj] at hopt
  have hce : ∑ i, maskedWeights d i * ce (repl W' pk (fun _ => 0)) (ex i) = ∑ i, maskedWeights d i * ce W' (ex i) :=
    sum_congr rfl fun i _ => by
      by_cases hi : i ∈ d
      · simp [maskedWeights, hi]
      · rw [ce_congr fun k => logits_repl_of_zero W' pk _ (hoff i hi) k]
  rw [hce, norm_sq_repl] at hopt
  have hsq : ∑ k, W' (k, pk) ^ 2 ≤ 0 := by
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero, add_zero] at hopt
    nlinarith
  funext k
  have := (sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (W' (k, pk))).mp
    (le_antisymm hsq (sum_nonneg fun _ _ => sq_nonneg _)) k (mem_univ k)
  exact pow_eq_zero_iff (two_ne_zero) |>.mp this

/-- the T5 core: `log K - g(u) ≥ (1 - 1/K) x b²/(4 x b² + 2λ)` from the optimality of `W` alone -/
theorem key_bound [Nonempty κ] (ex : ι → Example κ ρ) (d : Finset ι) (hm : d.Nonempty)
    (pk : ρ) {b : ℝ} (hb : b ≠ 0) (y : κ)
    (hd : ∀ i ∈ d, (ex i).φ = EuclideanSpace.single pk b ∧ (ex i).target = fun k => if k = y then 1 else 0)
    (hoff : ∀ i ∉ d, (ex i).φ pk = 0) {lam : ℝ} (hl : 0 < lam) {W : Params κ ρ}
    (h : IsMinOn (obj (maskedWeights ∅) ex lam) Set.univ W) :
    (1 - 1 / (Fintype.card κ : ℝ)) * ((d.card : ℝ) / Fintype.card ι) * b ^ 2 /
        (4 * ((d.card : ℝ) / Fintype.card ι) * b ^ 2 + 2 * lam) ≤
      Real.log (Fintype.card κ) - gKey b y (fun k => W (k, pk)) := by
  set K : ℝ := ((Fintype.card κ : ℕ) : ℝ) with hKdef
  set m : ℝ := ((d.card : ℕ) : ℝ) with hmdef
  set n : ℝ := ((Fintype.card ι : ℕ) : ℝ) with hndef
  have hK1 : 1 ≤ K := by rw [hKdef]; exact_mod_cast Fintype.card_pos
  have hm1 : 1 ≤ m := by rw [hmdef]; exact_mod_cast card_pos.mpr hm
  have hmn : m ≤ n := by rw [hmdef, hndef]; exact_mod_cast card_le_univ d
  have hn0 : 0 < n := by linarith
  have hb2 : 0 < b ^ 2 := by positivity
  set u : κ → ℝ := fun k => W (k, pk)
  set c := 1 - 1 / K with hc
  have hc0 : 0 ≤ c := by rw [hc, sub_nonneg, div_le_one (by linarith)]; exact hK1
  set a := n * lam / (2 * m * b ^ 2) with ha
  have ha0 : 0 ≤ a := by positivity
  set x := 1 / (2 * (1 + a)) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one (by positivity)]; linarith
  -- the competitor column
  set sc := x / b
  set v : κ → ℝ := fun k => sc * (if k = y then 1 else 0) - sc / K
  -- (1) optimality
  have hopt : obj (maskedWeights ∅) ex lam W ≤ obj (maskedWeights ∅) ex lam (repl W pk v) := h (Set.mem_univ _)
  simp only [obj] at hopt
  have hsplit : ∀ V : Params κ ρ, (∀ i ∉ d, ce V (ex i) = ce W (ex i)) →
      ∑ i, maskedWeights ∅ i * ce V (ex i) - ∑ i, maskedWeights ∅ i * ce W (ex i) =
        m / n * (gKey b y (fun k => V (k, pk)) - gKey b y u) := by
    intro V hV
    rw [← sum_sub_distrib, ← sum_add_sum_compl d]
    have h1 : ∑ i ∈ dᶜ, (maskedWeights ∅ i * ce V (ex i) - maskedWeights ∅ i * ce W (ex i)) = 0 :=
      sum_eq_zero fun i hi => by rw [hV i (mem_compl.mp hi), sub_self]
    have h2 : ∑ i ∈ d, (maskedWeights ∅ i * ce V (ex i) - maskedWeights ∅ i * ce W (ex i)) =
        ∑ i ∈ d, 1 / n * (gKey b y (fun k => V (k, pk)) - gKey b y u) :=
      sum_congr rfl fun i hi => by
        rw [ce_key V pk b y (hd i hi), ce_key W pk b y (hd i hi)]
        simp [maskedWeights, hndef]; ring
    rw [h1, add_zero, h2, sum_const, nsmul_eq_mul, ← hmdef]; ring
  have hV : ∀ i ∉ d, ce (repl W pk v) (ex i) = ce W (ex i) := fun i hi =>
    ce_congr fun k => logits_repl_of_zero W pk v (hoff i hi) k
  have hs := hsplit _ hV
  have hcol : (fun k => repl W pk v (k, pk)) = v := funext fun k => repl_apply W pk v k
  rw [hcol] at hs
  rw [norm_sq_repl] at hopt
  have hv2 : ∑ k, v k ^ 2 = sc ^ 2 * c := by
    have : ∀ k, v k ^ 2 = sc ^ 2 * ((1 - 2 / K) * (if k = y then 1 else 0) + 1 / K ^ 2) := by
      intro k; simp only [v]; split_ifs <;> ring
    simp only [this, ← mul_sum, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, ite_true, sum_const,
      card_univ, nsmul_eq_mul, ← hKdef, hc]
    field_simp; ring
  have hu2 : 0 ≤ ∑ k, u k ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  -- (2) the competitor's loss
  have hgv : gKey b y v = Real.log (1 + (K - 1) * exp (-x)) := by
    have hlse : lse (fun k => v k * b) = Real.log (exp x + (K - 1)) - x / K := by
      have : (fun k => v k * b) = fun k => (if k = y then x else 0) + (-(x / K)) := by
        funext k; simp only [v, sc]; split_ifs <;> field_simp <;> ring
      rw [this, lse_add_const]
      congr 1
      simp only [lse, partition]
      congr 1
      rw [← add_sum_erase _ _ (mem_univ y)]
      simp only [ite_true]
      rw [sum_congr rfl fun k hk => by rw [if_neg (ne_of_mem_erase hk)], sum_const, card_erase_of_mem (mem_univ y),
        card_univ, nsmul_eq_mul, exp_zero, mul_one, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    simp only [gKey, hlse, v, sc, ite_true, mul_one]
    have : exp x + (K - 1) = exp x * (1 + (K - 1) * exp (-x)) := by
      rw [mul_add, mul_one, ← mul_assoc, mul_comm (exp x), mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
    rw [this, Real.log_mul (exp_pos x).ne' (by positivity), Real.log_exp]
    field_simp; ring
  -- (3) log K - log(1 + (K-1)e^{-x}) ≥ c(x - x²)
  have hexp : exp (-x) ≤ 1 - x + x ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := -x) (by rw [abs_neg, abs_of_pos hx0]; exact hx1)
    have := (abs_le.mp this).2; nlinarith
  have hlog : c * (x - x ^ 2) ≤ Real.log K - Real.log (1 + (K - 1) * exp (-x)) := by
    have hy : 0 < (1 + (K - 1) * exp (-x)) / K := by positivity
    have hl := Real.log_le_sub_one_of_pos hy
    rw [Real.log_div (by positivity) (by positivity)] at hl
    have : 1 - (1 + (K - 1) * exp (-x)) / K = c * (1 - exp (-x)) := by rw [hc]; field_simp; ring
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : x - x ^ 2 ≤ 1 - exp (-x)) hc0]
  -- (4) combine
  have hmain : Real.log K - gKey b y u ≥ c * (x - x ^ 2) - n / m * (lam / 2) * (sc ^ 2 * c) := by
    have h3 : m / n * (gKey b y u - gKey b y v) ≤ lam / 2 * (sc ^ 2 * c) := by
      nlinarith [hopt, hs, hv2, hu2]
    have h4 : gKey b y u - gKey b y v ≤ n / m * (lam / 2 * (sc ^ 2 * c)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : (0:ℝ) < m)]
      have := mul_le_mul_of_nonneg_left h3 hn0.le
      rw [show n * (m / n * (gKey b y u - gKey b y v)) = (gKey b y u - gKey b y v) * m by
        field_simp] at this
      linarith
    rw [hgv] at h4; nlinarith [hlog]
  have hsc : sc ^ 2 = x ^ 2 / b ^ 2 := by simp only [sc]; rw [div_pow]
  rw [hsc] at hmain
  have hval : c * (x - x ^ 2) - n / m * (lam / 2) * (x ^ 2 / b ^ 2 * c) = c * m * b ^ 2 / (4 * m * b ^ 2 + 2 * n * lam) := by
    rw [hx, ha]; field_simp; ring
  rw [hval] at hmain
  have : c * (m / n) * b ^ 2 / (4 * (m / n) * b ^ 2 + 2 * lam) = c * m * b ^ 2 / (4 * m * b ^ 2 + 2 * n * lam) := by
    field_simp
  rw [this]; exact hmain

/-- T5.1 -/
theorem unique_key_self_influence [Nonempty κ] (ex : ι → Example κ ρ) (d : Finset ι) (hm : d.Nonempty)
    (pk : ρ) {b : ℝ} (hb : b ≠ 0) (y : κ)
    (hd : ∀ i ∈ d, (ex i).φ = EuclideanSpace.single pk b ∧ (ex i).target = fun k => if k = y then 1 else 0)
    (hoff : ∀ i ∉ d, (ex i).φ pk = 0) {lam : ℝ} (hl : 0 < lam) {W W' : Params κ ρ}
    (h : IsMinOn (obj (maskedWeights ∅) ex lam) Set.univ W)
    (h' : IsMinOn (obj (maskedWeights d) ex lam) Set.univ W') :
    (1 - 1 / (Fintype.card κ : ℝ)) * ((d.card : ℝ) / Fintype.card ι) * b ^ 2 /
        (4 * ((d.card : ℝ) / Fintype.card ι) * b ^ 2 + 2 * lam) ≤
      1 / (d.card : ℝ) * ∑ i ∈ d, (ce W' (ex i) - ce W (ex i)) := by
  have hk := key_bound ex d hm pk hb y hd hoff hl h
  rw [← gKey_zero b y] at hk
  have hm0 : (0 : ℝ) < d.card := by exact_mod_cast card_pos.mpr hm
  have : ∑ i ∈ d, (ce W' (ex i) - ce W (ex i)) = d.card * (gKey b y (fun _ => 0) - gKey b y (fun k => W (k, pk))) := by
    rw [sum_congr rfl fun i hi => by rw [ce_key W' pk b y (hd i hi), ce_key W pk b y (hd i hi),
      zero_col_fun ex d pk hoff hl h'], sum_const, nsmul_eq_mul]
  rw [this, ← mul_assoc, one_div_mul_cancel hm0.ne', one_mul]
  exact hk

theorem softmax_key [Nonempty κ] (W : Params κ ρ) (pk : ρ) (b : ℝ) (y : κ) :
    softmax (logits W (EuclideanSpace.single pk b)) y = exp (-gKey b y (fun k => W (k, pk))) := by
  have : logits W (EuclideanSpace.single pk b) = fun k => W (k, pk) * b := funext fun k => logits_single W pk b k
  rw [this, ← exp_log (softmax_pos _ y), log_softmax, gKey]
  ring_nf

/-- T5.1 (linear form) -/
theorem unique_key_self_influence_linear [Nonempty κ] (ex : ι → Example κ ρ) (d : Finset ι)
    (hm : d.Nonempty) (pk : ρ) {b : ℝ} (hb : b ≠ 0) (y : κ)
    (hd : ∀ i ∈ d, (ex i).φ = EuclideanSpace.single pk b ∧ (ex i).target = fun k => if k = y then 1 else 0)
    (hoff : ∀ i ∉ d, (ex i).φ pk = 0) {lam : ℝ} (hl : 0 < lam) {W W' : Params κ ρ}
    (h : IsMinOn (obj (maskedWeights ∅) ex lam) Set.univ W)
    (h' : IsMinOn (obj (maskedWeights d) ex lam) Set.univ W')
    (hsmall : (d.card : ℝ) / Fintype.card ι ≤ lam / (2 * b ^ 2)) :
    b ^ 2 * (1 - 1 / (Fintype.card κ : ℝ)) / (4 * lam) * ((d.card : ℝ) / Fintype.card ι) ≤
      1 / (d.card : ℝ) * ∑ i ∈ d, (ce W' (ex i) - ce W (ex i)) := by
  refine le_trans ?_ (unique_key_self_influence ex d hm pk hb y hd hoff hl h h')
  set x : ℝ := (d.card : ℝ) / Fintype.card ι
  have hx0 : 0 ≤ x := by positivity
  have hK1 : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have hc0 : 0 ≤ 1 - 1 / (Fintype.card κ : ℝ) := by rw [sub_nonneg, div_le_one (by linarith)]; exact hK1
  have hb2 : 0 < b ^ 2 := by positivity
  have hxb : 4 * x * b ^ 2 ≤ 2 * lam := by
    rw [le_div_iff₀ (by positivity)] at hsmall; linarith
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_nonneg (mul_nonneg (mul_nonneg hc0 hx0) hb2.le) (by linarith : (0:ℝ) ≤ 2 * lam - 4 * x * b ^ 2)
  nlinarith

/-- T5.2 -/
theorem memorised_probability [Nonempty κ] (ex : ι → Example κ ρ) (d : Finset ι)
    (pk : ρ) {b : ℝ} (hb : b ≠ 0) (y : κ)
    (hd : ∀ i ∈ d, (ex i).φ = EuclideanSpace.single pk b ∧ (ex i).target = fun k => if k = y then 1 else 0)
    (hoff : ∀ i ∉ d, (ex i).φ pk = 0) {lam : ℝ} (hl : 0 < lam) {W : Params κ ρ}
    (h : IsMinOn (obj (maskedWeights ∅) ex lam) Set.univ W) {i : ι} (hi : i ∈ d) :
    1 / (Fintype.card κ : ℝ) * exp ((1 - 1 / (Fintype.card κ : ℝ)) * ((d.card : ℝ) / Fintype.card ι) * b ^ 2 /
        (4 * ((d.card : ℝ) / Fintype.card ι) * b ^ 2 + 2 * lam)) ≤ softmax (logits W (ex i).φ) y := by
  have hk := key_bound ex d ⟨i, hi⟩ pk hb y hd hoff hl h
  have hK : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  rw [(hd i hi).1, softmax_key]
  set B := (1 - 1 / (Fintype.card κ : ℝ)) * ((d.card : ℝ) / Fintype.card ι) * b ^ 2 /
        (4 * ((d.card : ℝ) / Fintype.card ι) * b ^ 2 + 2 * lam)
  have e : 1 / (Fintype.card κ : ℝ) * exp B = exp (B - Real.log (Fintype.card κ)) := by
    rw [exp_sub, exp_log hK]; ring
  rw [e]; exact exp_le_exp.mpr (by linarith)

/-- T5.3 -/
theorem feldman_corollary [Nonempty κ] (ex : ι → Example κ ρ) (d : Finset ι)
    (pk : ρ) {b : ℝ} (hb : b ≠ 0) (y : κ)
    (hd : ∀ i ∈ d, (ex i).φ = EuclideanSpace.single pk b ∧ (ex i).target = fun k => if k = y then 1 else 0)
    (hoff : ∀ i ∉ d, (ex i).φ pk = 0) {lam : ℝ} (hl : 0 < lam) {W W' : Params κ ρ}
    (h : IsMinOn (obj (maskedWeights ∅) ex lam) Set.univ W)
    (h' : IsMinOn (obj (maskedWeights d) ex lam) Set.univ W') {i : ι} (hi : i ∈ d) :
    (1 - 1 / (Fintype.card κ : ℝ)) * ((d.card : ℝ) / Fintype.card ι) * b ^ 2 /
        ((Fintype.card κ : ℝ) * (4 * ((d.card : ℝ) / Fintype.card ι) * b ^ 2 + 2 * lam)) ≤
      softmax (logits W (ex i).φ) y - softmax (logits W' (ex i).φ) y := by
  have hk := key_bound ex d ⟨i, hi⟩ pk hb y hd hoff hl h
  have hK : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  rw [(hd i hi).1, softmax_key, softmax_key, zero_col_fun ex d pk hoff hl h', gKey_zero]
  set B := (1 - 1 / (Fintype.card κ : ℝ)) * ((d.card : ℝ) / Fintype.card ι) * b ^ 2 /
        (4 * ((d.card : ℝ) / Fintype.card ι) * b ^ 2 + 2 * lam)
  set g := gKey b y (fun k => W (k, pk))
  have e1 : exp (-g) = 1 / (Fintype.card κ : ℝ) * exp (Real.log (Fintype.card κ) - g) := by
    rw [exp_sub, exp_log hK]; field_simp; rw [← exp_add]; ring_nf; exact exp_zero
  have e2 : exp (-Real.log (Fintype.card κ)) = 1 / (Fintype.card κ : ℝ) := by rw [exp_neg, exp_log hK, one_div]
  rw [e1, e2, mul_comm (Fintype.card κ : ℝ), ← div_div]
  have h3 := add_one_le_exp (Real.log (Fintype.card κ) - g)
  rw [div_eq_mul_one_div B]
  nlinarith [mul_le_mul_of_nonneg_left (by linarith : B ≤ exp (Real.log (Fintype.card κ) - g) - 1)
    (by positivity : (0:ℝ) ≤ 1 / (Fintype.card κ : ℝ))]

end UniqueKey

section Gauge

/-- equality in the midpoint convexity of `lse` forces a constant difference -/
theorem lse_mid_eq {κ : Type*} [Fintype κ] [Nonempty κ] {z₁ z₂ : κ → ℝ}
    (h : lse (fun k => (z₁ k + z₂ k) / 2) = (lse z₁ + lse z₂) / 2) : ∃ c, ∀ k, z₁ k - z₂ k = c := by
  have hn : ∀ z : κ → ℝ, ‖(WithLp.toLp 2 fun k => exp (z k / 2) : EuclideanSpace ℝ κ)‖ = exp (lse z / 2) := by
    intro z
    rw [EuclideanSpace.norm_eq]
    have e1 : ∑ k, ‖(WithLp.toLp 2 fun k => exp (z k / 2) : EuclideanSpace ℝ κ) k‖ ^ 2 = exp (lse z / 2) ^ 2 := by
      rw [sq (exp (lse z / 2)), ← exp_add, add_halves, lse, exp_log (partition_pos z), partition]
      refine sum_congr rfl fun k _ => ?_
      simp only [PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
      rw [sq, ← exp_add, add_halves]
    rw [e1, Real.sqrt_sq (exp_pos _).le]
  set a : EuclideanSpace ℝ κ := WithLp.toLp 2 fun k => exp (z₁ k / 2)
  set b : EuclideanSpace ℝ κ := WithLp.toLp 2 fun k => exp (z₂ k / 2)
  have hin : ⟪a, b⟫ = ‖a‖ * ‖b‖ := by
    rw [hn z₁, hn z₂, ← exp_add, ← add_div, ← h, lse, exp_log (partition_pos _), partition]
    simp only [a, b, PiLp.inner_apply, PiLp.toLp_apply, RCLike.inner_apply, conj_trivial]
    refine sum_congr rfl fun k _ => ?_
    rw [← exp_add]; ring_nf
  have hab := inner_eq_norm_mul_iff_real.mp hin
  refine ⟨2 * (lse z₁ / 2 - lse z₂ / 2), fun k => ?_⟩
  have hk := congrArg (fun v : EuclideanSpace ℝ κ => v k) hab
  simp only [PiLp.smul_apply, smul_eq_mul, a, b, PiLp.toLp_apply, hn] at hk
  rw [← exp_add, ← exp_add] at hk
  have := exp_injective hk
  linarith

/-- T1.2b -/
theorem gauge_fixed_unique {κ ρ ι : Type*} [Fintype κ] [Fintype ρ] [Fintype ι] [Nonempty κ] {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (ex : ι → Example κ ρ)
    (hnd : ∀ u : EuclideanSpace ℝ ρ, (∀ i, w i ≠ 0 → ⟪u, (ex i).φ⟫ = 0) → u = 0)
    {W₁ W₂ : Params κ ρ} (hg₁ : ∀ p, ∑ k, W₁ (k, p) = 0) (hg₂ : ∀ p, ∑ k, W₂ (k, p) = 0)
    (h₁ : IsMinOn (obj w ex 0) Set.univ W₁) (h₂ : IsMinOn (obj w ex 0) Set.univ W₂) : W₁ = W₂ := by
  set M : Params κ ρ := (1 / 2 : ℝ) • W₁ + (1 / 2 : ℝ) • W₂
  have hM : ∀ φ k, logits M φ k = (logits W₁ φ k + logits W₂ φ k) / 2 := fun φ k => by
    simp only [M, logits_add, logits_smul]; ring
  have hcv : ∀ i, ce M (ex i) ≤ (ce W₁ (ex i) + ce W₂ (ex i)) / 2 := fun i => by
    have := (convexOn_ce (ex i)).2 (Set.mem_univ W₁) (Set.mem_univ W₂) (by norm_num : (0:ℝ) ≤ 1 / 2)
      (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this
    linarith
  have h12 : obj w ex 0 W₁ ≤ obj w ex 0 W₂ := h₁ (Set.mem_univ _)
  have h21 : obj w ex 0 W₂ ≤ obj w ex 0 W₁ := h₂ (Set.mem_univ _)
  have h1M : obj w ex 0 W₁ ≤ obj w ex 0 M := h₁ (Set.mem_univ _)
  simp only [obj, zero_div, zero_mul, add_zero] at h12 h21 h1M
  have hzero : ∑ i, w i * ((ce W₁ (ex i) + ce W₂ (ex i)) / 2 - ce M (ex i)) = 0 := by
    have hle : 0 ≤ ∑ i, w i * ((ce W₁ (ex i) + ce W₂ (ex i)) / 2 - ce M (ex i)) :=
      sum_nonneg fun i _ => mul_nonneg (hw i) (by linarith [hcv i])
    have : ∑ i, w i * ((ce W₁ (ex i) + ce W₂ (ex i)) / 2 - ce M (ex i)) =
        (∑ i, w i * ce W₁ (ex i) + ∑ i, w i * ce W₂ (ex i)) / 2 - ∑ i, w i * ce M (ex i) := by
      rw [← sum_add_distrib, sum_div, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    linarith
  have hterm := (sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hw i) (by linarith [hcv i])).mp hzero
  -- logit difference vanishes on weighted examples
  set D := W₁ - W₂
  have hD : ∀ i, w i ≠ 0 → ∀ k, logits D (ex i).φ k = 0 := by
    intro i hi k
    have e := hterm i (mem_univ i)
    rcases mul_eq_zero.mp e with e | e
    · exact absurd e hi
    have hl : lse (fun k => (logits W₁ (ex i).φ k + logits W₂ (ex i).φ k) / 2) =
        (lse (logits W₁ (ex i).φ) + lse (logits W₂ (ex i).φ)) / 2 := by
      have hmid : logits M (ex i).φ = fun k => (logits W₁ (ex i).φ k + logits W₂ (ex i).φ k) / 2 :=
        funext (hM _)
      simp only [ce, hmid] at e
      have : ∑ k, (ex i).target k * ((logits W₁ (ex i).φ k + logits W₂ (ex i).φ k) / 2) =
          (∑ k, (ex i).target k * logits W₁ (ex i).φ k + ∑ k, (ex i).target k * logits W₂ (ex i).φ k) / 2 := by
        rw [← sum_add_distrib, sum_div]; exact sum_congr rfl fun k _ => by ring
      linarith
    obtain ⟨c, hc⟩ := lse_mid_eq hl
    have hsum : ∑ k, logits D (ex i).φ k = 0 := by
      simp only [logits]
      rw [sum_comm]
      refine sum_eq_zero fun p _ => ?_
      rw [← sum_mul]
      simp only [D, PiLp.sub_apply, sum_sub_distrib, hg₁, hg₂, sub_zero, zero_mul]
    have hall : ∀ k, logits D (ex i).φ k = c := fun k => by rw [logits_sub]; exact hc k
    simp only [hall, sum_const, card_univ, nsmul_eq_mul] at hsum
    have hK : (Fintype.card κ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [hall k]
    exact (mul_eq_zero.mp hsum).resolve_left hK
  have hrow : ∀ k p, D (k, p) = 0 := by
    intro k p
    have hu := hnd (WithLp.toLp 2 fun p => D (k, p)) fun i hi => by
      rw [← hD i hi k]
      simp only [logits, PiLp.inner_apply, PiLp.toLp_apply, RCLike.inner_apply, conj_trivial]
      exact sum_congr rfl fun p _ => by ring
    have := congrArg (fun v : EuclideanSpace ℝ ρ => v p) hu
    simpa using this
  have : D = 0 := by ext ⟨k, p⟩; simpa using hrow k p
  exact sub_eq_zero.mp this

end Gauge

section Limit

theorem mem_of_mapClusterPt {X Y : Type*} [TopologicalSpace X] {l : Filter Y} {f : Y → X} {x : X} {s : Set X}
    (hx : MapClusterPt x l f) (hs : IsClosed s) (hev : ∀ᶠ y in l, f y ∈ s) : x ∈ s := by
  by_contra hxs
  have hfr : ∃ᶠ z in map f l, z ∉ s := ClusterPt.frequently hx (hs.isOpen_compl.mem_nhds hxs)
  obtain ⟨z, hz1, hz2⟩ := (hfr.and_eventually (show ∀ᶠ z in map f l, z ∈ s from hev)).exists
  exact hz1 hz2

/-- T1.3 -/
theorem lambda_to_zero {κ ρ ι : Type*} [Fintype κ] [Fintype ρ] [Fintype ι] [Nonempty κ] {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (ex : ι → Example κ ρ) (h1 : ∀ i, ∑ k, (ex i).target k = 1)
    (hnd : ∀ u : EuclideanSpace ℝ ρ, (∀ i, w i ≠ 0 → ⟪u, (ex i).φ⟫ = 0) → u = 0)
    {W₀ : Params κ ρ} (hg₀ : ∀ p, ∑ k, W₀ (k, p) = 0) (h₀ : IsMinOn (obj w ex 0) Set.univ W₀)
    {Wl : ℝ → Params κ ρ} (hWl : ∀ lam, 0 < lam → IsMinOn (obj w ex lam) Set.univ (Wl lam)) :
    Tendsto Wl (𝓝[>] 0) (𝓝 W₀) := by
  set G : Set (Params κ ρ) := {W | ∀ p, ∑ k, W (k, p) = 0}
  have hGc : IsClosed G := by
    simp only [G, Set.setOf_forall]
    refine isClosed_iInter fun p => isClosed_eq ?_ continuous_const
    exact continuous_finsetSum _ fun k _ => PiLp.continuous_apply 2 _ (k, p)
  -- (1) ridge minimisers are gauge-fixed
  have hgauge : ∀ lam, 0 < lam → Wl lam ∈ G := by
    intro lam hl p
    have hz := (isMinOn_obj_iff hw ex hl.le _).mp (hWl lam hl)
    have hp := congrArg (fun V : Params κ ρ => ∑ k, V (k, p)) hz
    simp only [gradObj, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
      PiLp.zero_apply, sum_const_zero] at hp
    have hcol : ∀ i, ∑ k, ceGrad (Wl lam) (ex i) (k, p) = 0 := fun i => by
      simp only [ceGrad, outer, PiLp.toLp_apply, ← sum_mul, sum_sub_distrib, sum_softmax, h1, sub_self, zero_mul]
    have : ∑ i, ∑ k, w i * ceGrad (Wl lam) (ex i) (k, p) = 0 :=
      sum_eq_zero fun i _ => by rw [← mul_sum, hcol, mul_zero]
    rw [WithLp.ofLp_sum] at hp
    simp only [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] at hp
    rw [sum_comm, this, zero_add] at hp
    exact (mul_eq_zero.mp hp).resolve_left hl.ne'
  -- (2) norm and value bounds
  have hval : ∀ lam, 0 < lam → obj w ex 0 (Wl lam) ≤ obj w ex 0 W₀ + lam / 2 * ‖W₀‖ ^ 2 ∧ ‖Wl lam‖ ≤ ‖W₀‖ := by
    intro lam hl
    have a : obj w ex lam (Wl lam) ≤ obj w ex lam W₀ := hWl lam hl (Set.mem_univ _)
    have b : obj w ex 0 W₀ ≤ obj w ex 0 (Wl lam) := h₀ (Set.mem_univ _)
    simp only [obj, zero_div, zero_mul, add_zero] at a b ⊢
    have hsq : ‖Wl lam‖ ^ 2 ≤ ‖W₀‖ ^ 2 := by nlinarith
    exact ⟨by nlinarith [sq_nonneg ‖Wl lam‖], pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.mp hsq⟩
  have hcont : Continuous (obj w ex 0) :=
    continuous_iff_continuousAt.mpr fun W => (hasGradientAt_obj w ex 0 W).differentiableAt.continuousAt
  refine (isCompact_closedBall (0 : Params κ ρ) ‖W₀‖).tendsto_nhds_of_unique_mapClusterPt ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with lam hl
    simpa using (hval lam hl).2
  · intro x _ hx
    have hxG : x ∈ G := mem_of_mapClusterPt hx hGc (by
      filter_upwards [self_mem_nhdsWithin] with lam hl using hgauge lam hl)
    have hxv : obj w ex 0 x ≤ obj w ex 0 W₀ := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hS : IsClosed {W | obj w ex 0 W ≤ obj w ex 0 W₀ + ε} := isClosed_le hcont continuous_const
      refine mem_of_mapClusterPt hx hS ?_
      have hδ : (0 : ℝ) < 2 * ε / (‖W₀‖ ^ 2 + 1) := by positivity
      filter_upwards [Ioo_mem_nhdsGT hδ] with lam hl
      have h2 := (hval lam hl.1).1
      have : lam / 2 * ‖W₀‖ ^ 2 ≤ ε := by
        have h3 := hl.2
        rw [lt_div_iff₀ (by positivity)] at h3
        nlinarith [sq_nonneg ‖W₀‖]
      show obj w ex 0 (Wl lam) ≤ obj w ex 0 W₀ + ε
      linarith
    have hxmin : IsMinOn (obj w ex 0) Set.univ x := fun W _ => hxv.trans (h₀ (Set.mem_univ W))
    exact gauge_fixed_unique hw ex hnd hxG hg₀ hxmin h₀

end Limit

end Proved2
