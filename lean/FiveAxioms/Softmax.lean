import FiveAxioms.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Function
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Softmax and log-sum-exp over a finite type -/

open Finset Real

namespace FiveAxioms

variable {ι : Type*} [Fintype ι]

/-- Cross-entropy of logits `z` against the label `y`. -/
noncomputable def crossEntropy (y : ι) (z : ι → ℝ) : ℝ := lse z - z y

/-- Kullback–Leibler divergence of finite distributions. -/
noncomputable def klDiv (p q : ι → ℝ) : ℝ := ∑ i, p i * (log (p i) - log (q i))

section Nonempty
variable [Nonempty ι]

theorem partition_pos (z : ι → ℝ) : 0 < partition z :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

theorem softmax_pos (z : ι → ℝ) (i : ι) : 0 < softmax z i :=
  div_pos (exp_pos _) (partition_pos z)

theorem sum_softmax (z : ι → ℝ) : ∑ i, softmax z i = 1 := by
  simp only [softmax, ← sum_div]
  exact div_self (partition_pos z).ne'

theorem log_softmax (z : ι → ℝ) (i : ι) : log (softmax z i) = z i - lse z := by
  rw [softmax, log_div (exp_pos _).ne' (partition_pos z).ne', log_exp, lse]

theorem crossEntropy_eq_neg_log (y : ι) (z : ι → ℝ) :
    crossEntropy y z = -log (softmax z y) := by
  rw [log_softmax, crossEntropy]; ring

omit [Nonempty ι] in
theorem partition_add_const (z : ι → ℝ) (c : ℝ) :
    partition (fun i => z i + c) = partition z * exp c := by
  simp [partition, exp_add, sum_mul]

omit [Nonempty ι] in
/-- Softmax is invariant under a common shift of the logits. -/
theorem softmax_add_const (z : ι → ℝ) (c : ℝ) (i : ι) :
    softmax (fun j => z j + c) i = softmax z i := by
  rw [softmax, softmax, partition_add_const, exp_add, mul_div_mul_right _ _ (exp_pos c).ne']

theorem lse_add_const (z : ι → ℝ) (c : ℝ) : lse (fun i => z i + c) = lse z + c := by
  rw [lse, partition_add_const, log_mul (partition_pos z).ne' (exp_pos c).ne', log_exp, lse]

theorem le_lse (z : ι → ℝ) (i : ι) : z i ≤ lse z := by
  rw [lse, le_log_iff_exp_le (partition_pos z)]
  exact single_le_sum (f := fun j => exp (z j)) (fun _ _ => (exp_pos _).le) (mem_univ i)

theorem lse_mono {z w : ι → ℝ} (h : ∀ i, z i ≤ w i) : lse z ≤ lse w :=
  log_le_log (partition_pos z) (sum_le_sum fun i _ => exp_le_exp.mpr (h i))

theorem lse_le_of_le {z w : ι → ℝ} {c : ℝ} (h : ∀ i, z i ≤ w i + c) : lse z ≤ lse w + c := by
  rw [← lse_add_const]; exact lse_mono h

/-- Log-sum-exp is 1-Lipschitz for the sup norm. -/
theorem abs_lse_sub_le {z w : ι → ℝ} {c : ℝ} (h : ∀ i, |z i - w i| ≤ c) :
    |lse z - lse w| ≤ c := by
  rw [abs_sub_le_iff]
  constructor
  · have := lse_le_of_le (z := z) (w := w) (c := c) fun i => by linarith [(abs_le.mp (h i)).2]
    linarith
  · have := lse_le_of_le (z := w) (w := z) (c := c) fun i => by linarith [(abs_le.mp (h i)).1]
    linarith

omit [Nonempty ι] in
/-- **Gibbs' inequality** for finite distributions. -/
theorem klDiv_nonneg {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hps : ∑ i, p i = 1) (hqs : ∑ i, q i = 1) : 0 ≤ klDiv p q := by
  have key : ∀ i, p i - q i ≤ p i * (log (p i) - log (q i)) := by
    intro i
    rcases (hp i).eq_or_lt with h | h
    · rw [← h]; simpa using (hq i).le
    · have h1 := log_le_sub_one_of_pos (div_pos (hq i) h)
      rw [log_div (hq i).ne' h.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 h.le
      have h3 : p i * (q i / p i - 1) = q i - p i := by field_simp
      rw [h3] at h2
      linarith
  have := sum_le_sum fun i (_ : i ∈ univ) => key i
  rw [sum_sub_distrib, hps, hqs, sub_self] at this
  exact this

/-- **Gibbs variational bound**: `⟨p, z⟩ - ∑ p log p ≤ lse z`. -/
theorem gibbs_variational {p : ι → ℝ} (z : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hps : ∑ i, p i = 1) :
    ∑ i, p i * z i - ∑ i, p i * log (p i) ≤ lse z := by
  have h := klDiv_nonneg hp (softmax_pos z) hps (sum_softmax z)
  have e : klDiv p (softmax z) = ∑ i, p i * log (p i) - ∑ i, p i * z i + lse z := by
    simp only [klDiv, log_softmax, mul_sub, sum_sub_distrib, ← sum_mul, hps]
    ring
  linarith

/-- The variational bound is attained at `softmax z`. -/
theorem gibbs_variational_eq (z : ι → ℝ) :
    ∑ i, softmax z i * z i - ∑ i, softmax z i * log (softmax z i) = lse z := by
  simp only [log_softmax, mul_sub, sum_sub_distrib, ← sum_mul, sum_softmax]
  ring

/-- **Log-sum-exp is convex.** -/
theorem convexOn_lse : ConvexOn ℝ Set.univ (lse : (ι → ℝ) → ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
  set w := a • x + b • y
  have hx := gibbs_variational x (fun i => (softmax_pos w i).le) (sum_softmax w)
  have hy := gibbs_variational y (fun i => (softmax_pos w i).le) (sum_softmax w)
  have hw := gibbs_variational_eq w
  have e : ∑ i, softmax w i * w i
      = a * ∑ i, softmax w i * x i + b * ∑ i, softmax w i * y i := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h1 := mul_le_mul_of_nonneg_left hx ha
  have h2 := mul_le_mul_of_nonneg_left hy hb
  simp only [smul_eq_mul]
  have hab : a + b = 1 := by assumption
  have h3 : ∑ i, softmax w i * log (softmax w i)
      = a * ∑ i, softmax w i * log (softmax w i) + b * ∑ i, softmax w i * log (softmax w i) := by
    rw [← add_mul, hab, one_mul]
  rw [← hw, e]
  nlinarith

/-- **Cross-entropy is convex in the logits.** -/
theorem convexOn_crossEntropy (y : ι) :
    ConvexOn ℝ Set.univ (crossEntropy y : (ι → ℝ) → ℝ) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
  have h := convexOn_lse.2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab
  simp only [crossEntropy, smul_eq_mul, Pi.add_apply, Pi.smul_apply] at h ⊢
  linarith

/-- Directional derivative of log-sum-exp is the softmax average. -/
theorem hasDerivAt_lse_line (z v : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => lse fun i => z i + s * v i)
      (∑ i, softmax (fun j => z j + t * v j) i * v i) t := by
  have h1 : ∀ i ∈ (univ : Finset ι),
      HasDerivAt (fun s : ℝ => exp (z i + s * v i)) (exp (z i + t * v i) * v i) t := by
    intro i _
    have := (((hasDerivAt_id t).mul_const (v i)).const_add (z i)).exp
    simpa using this
  have h2 := (HasDerivAt.fun_sum h1).log (partition_pos fun i => z i + t * v i).ne'
  have e : (∑ i, exp (z i + t * v i) * v i) / (∑ i, exp (z i + t * v i))
      = ∑ i, softmax (fun j => z j + t * v j) i * v i := by
    rw [sum_div]; exact sum_congr rfl fun i _ => by rw [softmax, partition]; ring
  rw [← e]; exact h2

/-- Fréchet derivative of log-sum-exp. -/
theorem hasFDerivAt_lse (z : ι → ℝ) :
    HasFDerivAt (lse : (ι → ℝ) → ℝ)
      (∑ i, softmax z i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) z := by
  have h1 : ∀ i ∈ (univ : Finset ι), HasFDerivAt (fun u : ι → ℝ => exp (u i))
      (exp (z i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) z :=
    fun i _ => (hasFDerivAt_apply i z).exp
  have h2 := (HasFDerivAt.fun_sum h1).log (partition_pos z).ne'
  have e : (∑ i, exp (z i))⁻¹ • ∑ i, exp (z i) • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : ι => ℝ) i
      = ∑ i, softmax z i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i := by
    rw [smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [smul_smul, softmax, partition, div_eq_inv_mul]
  rw [← e]; exact h2

/-- `lse z ≤ max z + log K`. -/
theorem lse_le_max_add_log {z : ι → ℝ} {m : ℝ} (h : ∀ i, z i ≤ m) :
    lse z ≤ m + log (Fintype.card ι) := by
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have : partition z ≤ exp m * Fintype.card ι := by
    calc partition z ≤ ∑ _i : ι, exp m := sum_le_sum fun i _ => exp_le_exp.mpr (h i)
      _ = _ := by simp [mul_comm]
  calc lse z ≤ log (exp m * Fintype.card ι) := log_le_log (partition_pos z) this
    _ = _ := by rw [log_mul (exp_pos _).ne' hc.ne', log_exp]

omit [Nonempty ι] in
/-- Softmax inverts `log` on positive probability vectors. -/
theorem softmax_log {p : ι → ℝ} (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (i : ι) :
    softmax (fun j => log (p j)) i = p i := by
  have : partition (fun j => log (p j)) = 1 := by
    rw [partition, ← hs]; exact sum_congr rfl fun j _ => exp_log (hp j)
  rw [softmax, this, div_one, exp_log (hp i)]

theorem hasDerivAt_softmax_line (z v : ι → ℝ) (i : ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ => softmax (fun j => z j + s * v j) i)
      (softmax (fun j => z j + t * v j) i *
        (v i - ∑ j, softmax (fun j => z j + t * v j) j * v j)) t := by
  have h1 := hasDerivAt_lse_line z v t
  have h2 : HasDerivAt (fun s : ℝ => z i + s * v i) (v i) t := by
    simpa using ((hasDerivAt_id t).mul_const (v i)).const_add (z i)
  have h3 := (h2.sub h1).exp
  have e : ∀ s : ℝ, softmax (fun j => z j + s * v j) i
      = exp (z i + s * v i - lse fun j => z j + s * v j) := fun s => by
    rw [← log_softmax (fun j => z j + s * v j) i, exp_log (softmax_pos _ i)]
  have h4 : (fun s : ℝ => softmax (fun j => z j + s * v j) i)
      = fun s : ℝ => exp (z i + s * v i - lse fun j => z j + s * v j) := funext e
  rw [h4, e t]
  exact h3

/-- **L10.** Softmax is 2-Lipschitz from `ℓ^∞` to `ℓ¹`. -/
theorem softmax_l1_lipschitz {z w : ι → ℝ} {c : ℝ} (h : ∀ i, |z i - w i| ≤ c) :
    ∑ i, |softmax z i - softmax w i| ≤ 2 * c := by
  set v : ι → ℝ := fun i => z i - w i with hv
  set s : ι → ℝ := fun i => SignType.sign (softmax z i - softmax w i) with hs
  have hs1 : ∀ i, |s i| ≤ 1 := by
    intro i
    simp only [hs]
    rcases lt_trichotomy (softmax z i - softmax w i) 0 with h0 | h0 | h0
    · simp [sign_neg h0]
    · simp [h0]
    · simp [sign_pos h0]
  let F : ℝ → ℝ := fun t => ∑ i, s i * softmax (fun j => w j + t * v j) i
  let F' : ℝ → ℝ := fun t => ∑ i, s i * (softmax (fun j => w j + t * v j) i *
        (v i - ∑ j, softmax (fun j => w j + t * v j) j * v j))
  have hF : ∀ t, HasDerivAt F (F' t) t := fun t =>
    HasDerivAt.fun_sum fun i _ => (hasDerivAt_softmax_line w v i t).const_mul (s i)
  have hb : ∀ t, ‖F' t‖ ≤ 2 * c := by
    intro t
    set p := softmax fun j => w j + t * v j with hp
    have hp0 : ∀ i, 0 < p i := softmax_pos _
    have hp1 : ∑ i, p i = 1 := sum_softmax _
    have hm : |∑ j, p j * v j| ≤ c := by
      calc |∑ j, p j * v j| ≤ ∑ j, |p j * v j| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, p j * c := sum_le_sum fun j _ => by
            rw [abs_mul, abs_of_pos (hp0 j)]
            exact mul_le_mul_of_nonneg_left (h j) (hp0 j).le
        _ = c := by rw [← sum_mul, hp1, one_mul]
    calc ‖F' t‖ ≤ ∑ i, |s i * (p i * (v i - ∑ j, p j * v j))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, p i * (2 * c) := sum_le_sum fun i _ => by
          rw [abs_mul, abs_mul, abs_of_pos (hp0 i)]
          have h3 : |v i - ∑ j, p j * v j| ≤ 2 * c :=
            (abs_sub _ _).trans (by linarith [h i])
          calc |s i| * (p i * |v i - ∑ j, p j * v j|)
              ≤ 1 * (p i * |v i - ∑ j, p j * v j|) :=
                mul_le_mul_of_nonneg_right (hs1 i) (mul_nonneg (hp0 i).le (abs_nonneg _))
            _ ≤ p i * (2 * c) := by
                rw [one_mul]; exact mul_le_mul_of_nonneg_left h3 (hp0 i).le
      _ = 2 * c := by rw [← sum_mul, hp1, one_mul]
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ)
    (fun t _ => (hF t).hasDerivWithinAt) (fun t _ => hb t) convex_univ
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
  have e : F 1 - F 0 = ∑ i, |softmax z i - softmax w i| := by
    simp only [F, hv, one_mul, zero_mul, add_zero, add_sub_cancel, ← sum_sub_distrib, ← mul_sub]
    exact sum_congr rfl fun i _ => sign_mul_self _
  rw [e] at key
  simpa using (le_abs_self _).trans key

end Nonempty
end FiveAxioms
