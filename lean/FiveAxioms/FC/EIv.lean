import Mathlib.Data.Nat.Log
import FiveAxioms.FC.Iv

/-! # FC6: interval primitives of the FC-DEF-E evaluator `E_s` (FC6_DESIGN §4, §12)

Integer endpoints at scale `2^-P` (`X.Iv.mem`). Point weights are rationals: a dot product with point weights accumulates exactly
and rounds once (`dotQ`); an interval dot product sums exact corner products and rounds once (`dotI`). `expI` encloses `exp` by
the Taylor bound of `ExplainDefs` at a reduced argument `|r| ≤ 1`, then squares `k` times with outward rounding. -/

namespace FiveAxioms.FC.Tab

open FiveAxioms.X FiveAxioms.ProvedX Finset

variable {P : ℕ}

/-- the rational `q` as an interval (floor / ceiling of `q·2^P`). -/
def ofQ (P : ℕ) (q : ℚ) : Iv := ⟨⌊q * 2 ^ P⌋, ⌈q * 2 ^ P⌉⟩
def tlo (I : Iv) (w : ℚ) : ℚ := if 0 ≤ w then I.lo * w else I.hi * w
def thi (I : Iv) (w : ℚ) : ℚ := if 0 ≤ w then I.hi * w else I.lo * w
/-- `x · w` for a rational point `w`. -/
def mulQ (I : Iv) (w : ℚ) : Iv := ⟨⌊tlo I w⌋, ⌈thi I w⌉⟩
/-- `∑_k x_k w_k` for rational points `w_k`: exact accumulation, one rounding. -/
def dotQ {n : ℕ} (x : Fin n → Iv) (w : Fin n → ℚ) : Iv := ⟨⌊∑ k, tlo (x k) (w k)⌋, ⌈∑ k, thi (x k) (w k)⌉⟩
def clo (I J : Iv) : ℤ := min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi))
def chi (I J : Iv) : ℤ := max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))
/-- `∑_k x_k y_k` for intervals: exact corner sums, one rounding. -/
def dotI (P : ℕ) {n : ℕ} (x y : Fin n → Iv) : Iv := ⟨fdivP P (∑ k, clo (x k) (y k)), cdivP P (∑ k, chi (x k) (y k))⟩
def sumI {n : ℕ} (x : Fin n → Iv) : Iv := ⟨∑ k, (x k).lo, ∑ k, (x k).hi⟩
/-- `x / y` for `y ∈ J`, `J.lo > 0`. -/
def divI (P : ℕ) (I J : Iv) : Iv := Iv.mul P I (Iv.recip P J)
def sqI (P : ℕ) (I : Iv) : Iv :=
  if 0 ≤ I.lo then ⟨fdivP P (I.lo * I.lo), cdivP P (I.hi * I.hi)⟩
  else if I.hi ≤ 0 then ⟨fdivP P (I.hi * I.hi), cdivP P (I.lo * I.lo)⟩
  else ⟨0, cdivP P (max (I.lo * I.lo) (I.hi * I.hi))⟩
def absI (I : Iv) : Iv := if 0 ≤ I.lo then I else if I.hi ≤ 0 then I.neg else ⟨0, max (-I.lo) I.hi⟩
def minI (I J : Iv) : Iv := ⟨min I.lo J.lo, min I.hi J.hi⟩
def maxI (I J : Iv) : Iv := ⟨max I.lo J.lo, max I.hi J.hi⟩
/-- clamp below at 0 (`max x 0`). -/
def posI (I : Iv) : Iv := ⟨max I.lo 0, max I.hi 0⟩

theorem lo_le_hi {x : ℝ} {I : Iv} (h : Iv.mem P x I) : I.lo ≤ I.hi := by
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  have := (div_le_div_iff_of_pos_right hP).1 (le_trans h.1 h.2); exact_mod_cast this

theorem mem_ofQ (q : ℚ) : Iv.mem P (q : ℝ) (ofQ P q) := by
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  unfold ofQ; constructor
  · rw [div_le_iff₀ hP]; have := Int.floor_le (q * 2 ^ P); exact_mod_cast this
  · rw [le_div_iff₀ hP]; have := Int.le_ceil (q * 2 ^ P); exact_mod_cast this

theorem tlo_le {x : ℝ} {I : Iv} (h : Iv.mem P x I) (w : ℚ) : ((tlo I w : ℚ) : ℝ) / 2 ^ P ≤ x * w := by
  obtain ⟨h1, h2⟩ := h; unfold tlo; split_ifs with hw
  · have hw' : (0 : ℝ) ≤ w := by exact_mod_cast hw
    push_cast; rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right h1 hw'
  · have hw' : (w : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (not_le.1 hw))
    push_cast; rw [mul_div_right_comm]; exact mul_le_mul_of_nonpos_right h2 hw'

theorem le_thi {x : ℝ} {I : Iv} (h : Iv.mem P x I) (w : ℚ) : x * w ≤ ((thi I w : ℚ) : ℝ) / 2 ^ P := by
  obtain ⟨h1, h2⟩ := h; unfold thi; split_ifs with hw
  · have hw' : (0 : ℝ) ≤ w := by exact_mod_cast hw
    push_cast; rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right h2 hw'
  · have hw' : (w : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (not_le.1 hw))
    push_cast; rw [mul_div_right_comm]; exact mul_le_mul_of_nonpos_right h1 hw'

theorem floor_div_le (q : ℚ) : ((⌊q⌋ : ℤ) : ℝ) / 2 ^ P ≤ (q : ℝ) / 2 ^ P := by
  have : ((⌊q⌋ : ℤ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Int.floor_le q
  exact div_le_div_of_nonneg_right this (by positivity)

theorem le_ceil_div (q : ℚ) : (q : ℝ) / 2 ^ P ≤ ((⌈q⌉ : ℤ) : ℝ) / 2 ^ P := by
  have : (q : ℝ) ≤ ((⌈q⌉ : ℤ) : ℝ) := by exact_mod_cast Int.le_ceil q
  exact div_le_div_of_nonneg_right this (by positivity)

theorem mem_mulQ {x : ℝ} {I : Iv} (h : Iv.mem P x I) (w : ℚ) : Iv.mem P (x * w) (mulQ I w) :=
  ⟨le_trans (floor_div_le _) (tlo_le h w), le_trans (le_thi h w) (le_ceil_div _)⟩

theorem mem_dotQ {n : ℕ} (xr : Fin n → ℝ) (x : Fin n → Iv) (w : Fin n → ℚ) (h : ∀ k, Iv.mem P (xr k) (x k)) :
    Iv.mem P (∑ k, xr k * w k) (dotQ x w) := by
  constructor
  · refine le_trans (floor_div_le _) ?_
    push_cast; rw [Finset.sum_div]; exact Finset.sum_le_sum fun k _ => tlo_le (h k) (w k)
  · refine le_trans ?_ (le_ceil_div _)
    push_cast; rw [Finset.sum_div]; exact Finset.sum_le_sum fun k _ => le_thi (h k) (w k)

theorem lin_bd (X a b t : ℝ) (h1 : a ≤ X) (h2 : X ≤ b) : min (a * t) (b * t) ≤ X * t ∧ X * t ≤ max (a * t) (b * t) := by
  rcases le_total 0 t with ht | ht
  · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right h1 ht), le_trans (mul_le_mul_of_nonneg_right h2 ht) (le_max_right _ _)⟩
  · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right h2 ht), le_trans (mul_le_mul_of_nonpos_right h1 ht) (le_max_left _ _)⟩

theorem corner {x y : ℝ} {I J : Iv} (hx : Iv.mem P x I) (hy : Iv.mem P y J) :
    ((clo I J : ℤ) : ℝ) / 2 ^ P / 2 ^ P ≤ x * y ∧ x * y ≤ ((chi I J : ℤ) : ℝ) / 2 ^ P / 2 ^ P := by
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy
  have hp : (0 : ℝ) < 2 ^ P := by positivity
  set q : ℝ := 2 ^ P
  have a1 : (I.lo : ℝ) ≤ x * q := by rwa [div_le_iff₀ hp] at h1
  have a2 : x * q ≤ (I.hi : ℝ) := by rwa [le_div_iff₀ hp] at h2
  have a3 : (J.lo : ℝ) ≤ y * q := by rwa [div_le_iff₀ hp] at h3
  have a4 : y * q ≤ (J.hi : ℝ) := by rwa [le_div_iff₀ hp] at h4
  have hxy : x * y = (x * q) * (y * q) / q / q := by field_simp
  rw [hxy]
  have L1 := lin_bd (x * q) _ _ (y * q) a1 a2
  have L2 := lin_bd (y * q) _ _ (I.lo : ℝ) a3 a4
  have L3 := lin_bd (y * q) _ _ (I.hi : ℝ) a3 a4
  have lo_le : ((clo I J : ℤ) : ℝ) ≤ (x * q) * (y * q) := by
    unfold clo; push_cast
    refine le_trans ?_ L1.1
    rw [mul_comm (I.lo : ℝ) (y * q), mul_comm (I.hi : ℝ) (y * q)]
    refine le_min (le_trans (min_le_left _ _) ?_) (le_trans (min_le_right _ _) ?_)
    · rw [mul_comm (I.lo : ℝ), mul_comm (I.lo : ℝ)]; exact L2.1
    · rw [mul_comm (I.hi : ℝ), mul_comm (I.hi : ℝ)]; exact L3.1
  have le_hi : (x * q) * (y * q) ≤ ((chi I J : ℤ) : ℝ) := by
    unfold chi; push_cast
    refine le_trans L1.2 ?_
    rw [mul_comm (I.lo : ℝ) (y * q), mul_comm (I.hi : ℝ) (y * q)]
    refine max_le (le_trans ?_ (le_max_left _ _)) (le_trans ?_ (le_max_right _ _))
    · rw [mul_comm (I.lo : ℝ), mul_comm (I.lo : ℝ)]; exact L2.2
    · rw [mul_comm (I.hi : ℝ), mul_comm (I.hi : ℝ)]; exact L3.2
  constructor
  · exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right lo_le hp.le) hp.le
  · exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right le_hi hp.le) hp.le

theorem mem_dotI {n : ℕ} (xr yr : Fin n → ℝ) (x y : Fin n → Iv) (hx : ∀ k, Iv.mem P (xr k) (x k)) (hy : ∀ k, Iv.mem P (yr k) (y k)) :
    Iv.mem P (∑ k, xr k * yr k) (dotI P x y) := by
  have hp : (0 : ℝ) < 2 ^ P := by positivity
  constructor
  · refine le_trans (div_le_div_of_nonneg_right (fdivP_le P _) hp.le) ?_
    push_cast; rw [Finset.sum_div, Finset.sum_div]; exact Finset.sum_le_sum fun k _ => (corner (hx k) (hy k)).1
  · refine le_trans ?_ (div_le_div_of_nonneg_right (le_cdivP P _) hp.le)
    push_cast; rw [Finset.sum_div, Finset.sum_div]; exact Finset.sum_le_sum fun k _ => (corner (hx k) (hy k)).2

theorem mem_sumI {n : ℕ} (xr : Fin n → ℝ) (x : Fin n → Iv) (h : ∀ k, Iv.mem P (xr k) (x k)) : Iv.mem P (∑ k, xr k) (sumI x) := by
  unfold sumI; constructor
  · push_cast; rw [Finset.sum_div]; exact Finset.sum_le_sum fun k _ => (h k).1
  · push_cast; rw [Finset.sum_div]; exact Finset.sum_le_sum fun k _ => (h k).2

theorem mem_divI {x y : ℝ} {I J : Iv} (hx : Iv.mem P x I) (hy : Iv.mem P y J) (hJ : 0 < J.lo) : Iv.mem P (x / y) (divI P I J) := by
  rw [div_eq_mul_one_div]; exact iv_mem_mul hx (iv_mem_recip hy hJ)

theorem mem_sqI {x : ℝ} {I : Iv} (h : Iv.mem P x I) : Iv.mem P (x ^ 2) (sqI P I) := by
  have hp : (0 : ℝ) < 2 ^ P := by positivity
  obtain ⟨h1, h2⟩ := h
  set q : ℝ := 2 ^ P
  have a1 : (I.lo : ℝ) ≤ x * q := by rwa [div_le_iff₀ hp] at h1
  have a2 : x * q ≤ (I.hi : ℝ) := by rwa [le_div_iff₀ hp] at h2
  have e : x ^ 2 = (x * q) * (x * q) / q / q := by field_simp
  have F : ∀ m : ℤ, ((fdivP P m : ℤ) : ℝ) / q ≤ (m : ℝ) / q / q := fun m => div_le_div_of_nonneg_right (fdivP_le P m) hp.le
  have C : ∀ m : ℤ, (m : ℝ) / q / q ≤ ((cdivP P m : ℤ) : ℝ) / q := fun m => div_le_div_of_nonneg_right (le_cdivP P m) hp.le
  have D : ∀ a b : ℝ, a ≤ b → a / q / q ≤ b / q / q := fun a b hab =>
    div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hab hp.le) hp.le
  unfold sqI; split_ifs with c1 c2
  · have c1' : (0 : ℝ) ≤ I.lo := by exact_mod_cast c1
    rw [e]; constructor
    · refine le_trans (F _) (D _ _ ?_); push_cast; nlinarith
    · refine le_trans (D _ _ ?_) (C _); push_cast; nlinarith
  · have c2' : (I.hi : ℝ) ≤ 0 := by exact_mod_cast c2
    rw [e]; constructor
    · refine le_trans (F _) (D _ _ ?_); push_cast; nlinarith
    · refine le_trans (D _ _ ?_) (C _); push_cast; nlinarith
  · rw [e]; constructor
    · simp only [Int.cast_zero, zero_div]; exact div_nonneg (div_nonneg (mul_self_nonneg _) hp.le) hp.le
    · refine le_trans (D _ _ ?_) (C _); push_cast
      rcases le_total 0 (x * q) with hx | hx
      · exact le_trans (by nlinarith) (le_max_right _ _)
      · exact le_trans (by nlinarith) (le_max_left _ _)

theorem mem_absI {x : ℝ} {I : Iv} (h : Iv.mem P x I) : Iv.mem P |x| (absI I) := by
  have hp : (0 : ℝ) < 2 ^ P := by positivity
  obtain ⟨h1, h2⟩ := h
  unfold absI; split_ifs with c1 c2
  · have : (0 : ℝ) ≤ I.lo := by exact_mod_cast c1
    have hx : 0 ≤ x := le_trans (by positivity) h1
    rw [abs_of_nonneg hx]; exact ⟨h1, h2⟩
  · have : (I.hi : ℝ) ≤ 0 := by exact_mod_cast c2
    have hx : x ≤ 0 := le_trans h2 (div_nonpos_of_nonpos_of_nonneg this hp.le)
    rw [abs_of_nonpos hx]; exact iv_mem_neg ⟨h1, h2⟩
  · constructor
    · simp only [Int.cast_zero, zero_div]; exact abs_nonneg x
    · push_cast; rw [abs_le]; constructor
      · have : -(((-I.lo : ℤ) : ℝ) ⊔ (I.hi : ℝ)) ≤ (I.lo : ℝ) := by push_cast; linarith [le_max_left (-(I.lo : ℝ)) (I.hi : ℝ)]
        calc -(((-(I.lo : ℝ)) ⊔ (I.hi : ℝ)) / 2 ^ P) = (-((-(I.lo : ℝ)) ⊔ (I.hi : ℝ))) / 2 ^ P := by ring
          _ ≤ (I.lo : ℝ) / 2 ^ P := div_le_div_of_nonneg_right (by push_cast at this; linarith) hp.le
          _ ≤ x := h1
      · exact le_trans h2 (div_le_div_of_nonneg_right (le_max_right _ _) hp.le)

theorem mem_minI {x y : ℝ} {I J : Iv} (hx : Iv.mem P x I) (hy : Iv.mem P y J) : Iv.mem P (min x y) (minI I J) := by
  have hp : (0 : ℝ) < 2 ^ P := by positivity
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy
  simp only [Iv.mem, minI]; push_cast
  constructor
  · rw [← min_div_div_right hp.le]; exact min_le_min h1 h3
  · rw [← min_div_div_right hp.le]; exact min_le_min h2 h4

theorem mem_maxI {x y : ℝ} {I J : Iv} (hx : Iv.mem P x I) (hy : Iv.mem P y J) : Iv.mem P (max x y) (maxI I J) := by
  have hp : (0 : ℝ) < 2 ^ P := by positivity
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy
  simp only [Iv.mem, maxI]; push_cast
  constructor
  · rw [← max_div_div_right hp.le]; exact max_le_max h1 h3
  · rw [← max_div_div_right hp.le]; exact max_le_max h2 h4

theorem mem_posI {x : ℝ} {I : Iv} (h : Iv.mem P x I) : Iv.mem P (max x 0) (posI I) := by
  have := mem_maxI h (show Iv.mem P 0 ⟨0, 0⟩ by simp [Iv.mem]); simpa [maxI, posI] using this

/-! ## exp -/

def sqF (P : ℕ) : ℕ → ℤ → ℤ
  | 0, a => a
  | k + 1, a => sqF P k (fdivP P (a * a))
def sqC (P : ℕ) : ℕ → ℤ → ℤ
  | 0, a => a
  | k + 1, a => sqC P k (cdivP P (a * a))
/-- reduction exponent: `|x| < 2^(P + k)` with room. -/
def expK (P : ℕ) (x : ℤ) : ℕ := Nat.log 2 (x.natAbs / 2 ^ P) + 2
def EXPN : ℕ := 22
def expLoI (P : ℕ) (x : ℤ) : ℤ :=
  let k := expK P x; let r : ℚ := (x : ℚ) / 2 ^ (P + k); let lo := ⌊(taylor r EXPN - expErr r EXPN) * 2 ^ P⌋
  if lo ≤ 0 then 0 else sqF P k lo
def expHiI (P : ℕ) (x : ℤ) : ℤ :=
  let k := expK P x; let r : ℚ := (x : ℚ) / 2 ^ (P + k); sqC P k ⌈(taylor r EXPN + expErr r EXPN) * 2 ^ P⌉
def expI (P : ℕ) (I : Iv) : Iv := ⟨expLoI P I.lo, expHiI P I.hi⟩

theorem sqF_le (k : ℕ) : ∀ (a : ℤ) (z : ℝ), 0 ≤ a → (a : ℝ) / 2 ^ P ≤ Real.exp z →
    ((sqF P k a : ℤ) : ℝ) / 2 ^ P ≤ Real.exp (z * 2 ^ k) := by
  have hp : (0 : ℝ) < 2 ^ P := by positivity
  induction k with
  | zero => intro a z _ h; simpa [sqF] using h
  | succ k ih =>
    intro a z ha h
    simp only [sqF]
    have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
    have hpos : 0 ≤ fdivP P (a * a) := Int.ediv_nonneg (mul_nonneg ha ha) (by positivity)
    have step : ((fdivP P (a * a) : ℤ) : ℝ) / 2 ^ P ≤ Real.exp (2 * z) := by
      have h1 := fdivP_le P (a * a)
      have h2 : ((a * a : ℤ) : ℝ) / 2 ^ P / 2 ^ P = ((a : ℝ) / 2 ^ P) ^ 2 := by push_cast; ring
      calc ((fdivP P (a * a) : ℤ) : ℝ) / 2 ^ P ≤ ((a * a : ℤ) : ℝ) / 2 ^ P / 2 ^ P := div_le_div_of_nonneg_right h1 hp.le
        _ = ((a : ℝ) / 2 ^ P) ^ 2 := h2
        _ ≤ Real.exp z ^ 2 := pow_le_pow_left₀ (by positivity) h 2
        _ = Real.exp (2 * z) := by rw [← Real.exp_natCast_mul]; norm_num
    have := ih _ (2 * z) hpos step
    rw [show z * 2 ^ (k + 1) = 2 * z * 2 ^ k by ring]; exact this

theorem le_sqC (k : ℕ) : ∀ (a : ℤ) (z : ℝ), Real.exp z ≤ (a : ℝ) / 2 ^ P →
    Real.exp (z * 2 ^ k) ≤ ((sqC P k a : ℤ) : ℝ) / 2 ^ P := by
  have hp : (0 : ℝ) < 2 ^ P := by positivity
  induction k with
  | zero => intro a z h; simpa [sqC] using h
  | succ k ih =>
    intro a z h
    simp only [sqC]
    have step : Real.exp (2 * z) ≤ ((cdivP P (a * a) : ℤ) : ℝ) / 2 ^ P := by
      have h1 := le_cdivP P (a * a)
      have h2 : ((a * a : ℤ) : ℝ) / 2 ^ P / 2 ^ P = ((a : ℝ) / 2 ^ P) ^ 2 := by push_cast; ring
      calc Real.exp (2 * z) = Real.exp z ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
        _ ≤ ((a : ℝ) / 2 ^ P) ^ 2 := pow_le_pow_left₀ (Real.exp_pos z).le h 2
        _ = ((a * a : ℤ) : ℝ) / 2 ^ P / 2 ^ P := h2.symm
        _ ≤ _ := div_le_div_of_nonneg_right h1 hp.le
    have := ih _ (2 * z) step
    rw [show z * 2 ^ (k + 1) = 2 * z * 2 ^ k by ring]; exact this

theorem expK_bound (x : ℤ) : |(x : ℚ) / 2 ^ (P + expK P x)| ≤ 1 := by
  set n := x.natAbs / 2 ^ P
  have hn : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hx : x.natAbs < 2 ^ (P + expK P x) := by
    have h1 : x.natAbs < (n + 1) * 2 ^ P := by
      have := Nat.lt_div_mul_add (a := x.natAbs) (b := 2 ^ P) (by positivity); rw [add_mul, one_mul]; exact this
    have h2 : (n + 1) * 2 ^ P ≤ 2 ^ (Nat.log 2 n + 1) * 2 ^ P := Nat.mul_le_mul_right _ hn
    have h3 : 2 ^ (Nat.log 2 n + 1) * 2 ^ P ≤ 2 ^ (P + expK P x) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (show Nat.log 2 n + 1 + P ≤ P + (Nat.log 2 n + 2) by omega)
    omega
  rw [abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ (P + expK P x)), div_le_one (by positivity)]
  have : ((x.natAbs : ℕ) : ℚ) < ((2 ^ (P + expK P x) : ℕ) : ℚ) := by exact_mod_cast hx
  rw [Nat.cast_natAbs] at this; push_cast at this; exact_mod_cast this.le

theorem exp_red (x : ℤ) : Real.exp ((x : ℝ) / 2 ^ P) =
    Real.exp ((((x : ℚ) / 2 ^ (P + expK P x) : ℚ) : ℝ) * 2 ^ expK P x) := by
  congr 1; push_cast; rw [pow_add]; field_simp

theorem expLoI_le (x : ℤ) : ((expLoI P x : ℤ) : ℝ) / 2 ^ P ≤ Real.exp ((x : ℝ) / 2 ^ P) := by
  have hp : (0 : ℝ) < 2 ^ P := by positivity
  simp only [expLoI]
  split_ifs with h
  · simp only [Int.cast_zero, zero_div]; exact (Real.exp_pos _).le
  · set r : ℚ := (x : ℚ) / 2 ^ (P + expK P x)
    have hb := (expInterval_sound r 0 EXPN (by simpa using expK_bound (P := P) x) (by norm_num [EXPN])).1
    have hlo : (0 : ℚ) < taylor r EXPN - expErr r EXPN := by
      by_contra hc; rw [not_lt] at hc
      have : ⌊(taylor r EXPN - expErr r EXPN) * 2 ^ P⌋ ≤ 0 := Int.floor_nonpos (mul_nonpos_of_nonpos_of_nonneg hc (by positivity))
      exact h this
    have e : X.expLo r 0 EXPN = taylor r EXPN - expErr r EXPN := by
      simp only [X.expLo, pow_zero, div_one, pow_one, not_le.2 hlo, ite_false]
    rw [e] at hb
    rw [exp_red]
    refine sqF_le _ _ _ (le_of_lt (not_le.1 h)) ?_
    calc ((⌊(taylor r EXPN - expErr r EXPN) * 2 ^ P⌋ : ℤ) : ℝ) / 2 ^ P ≤ ((taylor r EXPN - expErr r EXPN : ℚ) : ℝ) := by
          rw [div_le_iff₀ hp]; have := Int.floor_le ((taylor r EXPN - expErr r EXPN) * 2 ^ P); exact_mod_cast this
      _ ≤ _ := hb

theorem le_expHiI (x : ℤ) : Real.exp ((x : ℝ) / 2 ^ P) ≤ ((expHiI P x : ℤ) : ℝ) / 2 ^ P := by
  have hp : (0 : ℝ) < 2 ^ P := by positivity
  simp only [expHiI]
  set r : ℚ := (x : ℚ) / 2 ^ (P + expK P x)
  have hb := (expInterval_sound r 0 EXPN (by simpa using expK_bound (P := P) x) (by norm_num [EXPN])).2
  have e : X.expHi r 0 EXPN = taylor r EXPN + expErr r EXPN := by simp [X.expHi]
  rw [e] at hb
  rw [exp_red]
  refine le_sqC _ _ _ ?_
  calc Real.exp (r : ℝ) ≤ ((taylor r EXPN + expErr r EXPN : ℚ) : ℝ) := hb
    _ ≤ _ := by rw [le_div_iff₀ hp]; have := Int.le_ceil ((taylor r EXPN + expErr r EXPN) * 2 ^ P); exact_mod_cast this

theorem mem_expI {x : ℝ} {I : Iv} (h : Iv.mem P x I) : Iv.mem P (Real.exp x) (expI P I) :=
  ⟨le_trans (expLoI_le _) (Real.exp_le_exp.2 h.1), le_trans (Real.exp_le_exp.2 h.2) (le_expHiI _)⟩

end FiveAxioms.FC.Tab
