import FiveAxioms.Explain
import FiveAxioms.FC.TabChk

/-! # FC6: high-precision interval primitives (reciprocal, square root, negation, subtraction)

Same representation as `X.Iv` (integer endpoints at scale `2^-P`, `X.Iv.mem`). With `iv_mem_add`, `iv_mem_mul`, `ivQ_mem`
(Explain.lean) these enclose every quantity of the FC tables and of the FC-DEF-E evaluator. -/

namespace FiveAxioms.FC.Tab

open FiveAxioms.X FiveAxioms.ProvedX

def Iv.sub (I J : Iv) : Iv := I.add J.neg
/-- `1/x` for `x ∈ I`, `I.lo > 0`: floor and ceiling of `2^(2P) / endpoint`. -/
def Iv.recip (P : ℕ) (I : Iv) : Iv := ⟨(2 ^ (2 * P) : ℤ) / I.hi, -((-(2 ^ (2 * P) : ℤ)) / I.lo)⟩
/-- `√x` for `x ∈ I`, `I.lo ≥ 0`: `Nat.sqrt` of the endpoints at scale `2^(2P)`. -/
def Iv.sqrt (P : ℕ) (I : Iv) : Iv := ⟨(Nat.sqrt (I.lo.toNat * 2 ^ P) : ℤ), (Nat.sqrt (I.hi.toNat * 2 ^ P) : ℤ) + 1⟩

theorem iv_mem_neg {P : ℕ} {x : ℝ} {I : Iv} (hx : Iv.mem P x I) : Iv.mem P (-x) I.neg := by
  obtain ⟨h1, h2⟩ := hx; simp only [Iv.mem, Iv.neg, Int.cast_neg, neg_div]; constructor <;> linarith

theorem iv_mem_sub {P : ℕ} {x y : ℝ} {I J : Iv} (hx : Iv.mem P x I) (hy : Iv.mem P y J) : Iv.mem P (x - y) (Iv.sub I J) := by
  rw [sub_eq_add_neg]; exact iv_mem_add hx (iv_mem_neg hy)

theorem iv_mem_recip {P : ℕ} {x : ℝ} {I : Iv} (hx : Iv.mem P x I) (hlo : 0 < I.lo) : Iv.mem P (1 / x) (Iv.recip P I) := by
  obtain ⟨h1, h2⟩ := hx
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  have hl : (0 : ℝ) < I.lo := by exact_mod_cast hlo
  have hhi : (0 : ℤ) < I.hi := by
    have : (I.lo : ℝ) / 2 ^ P ≤ (I.hi : ℝ) / 2 ^ P := le_trans h1 h2
    have := (div_le_div_iff_of_pos_right hP).1 this; exact_mod_cast lt_of_lt_of_le hl this
  have hh : (0 : ℝ) < I.hi := by exact_mod_cast hhi
  have hxpos : 0 < x := lt_of_lt_of_le (by positivity) h1
  have e2 : (2 : ℝ) ^ (2 * P) = 2 ^ P * 2 ^ P := by rw [two_mul, pow_add]
  constructor
  · -- floor(2^(2P)/hi)/2^P ≤ 2^P/hi ≤ 1/x
    have f1 : (((2 ^ (2 * P) : ℤ) / I.hi : ℤ) : ℝ) ≤ (2 : ℝ) ^ (2 * P) / I.hi := by
      have := Int.ediv_mul_le (2 ^ (2 * P) : ℤ) (ne_of_gt hhi)
      rw [le_div_iff₀ hh]; exact_mod_cast this
    have f2 : (2 : ℝ) ^ (2 * P) / I.hi / 2 ^ P ≤ 1 / x := by
      have e : (2 : ℝ) ^ (2 * P) / I.hi / 2 ^ P = 2 ^ P / I.hi := by rw [e2]; field_simp
      rw [e, div_le_div_iff₀ hh hxpos]
      have := (le_div_iff₀ hP).1 h2; linarith
    exact le_trans (div_le_div_of_nonneg_right f1 hP.le) f2
  · -- 1/x ≤ 2^P/lo ≤ ceil(2^(2P)/lo)/2^P
    have c1 : (2 : ℝ) ^ (2 * P) / I.lo ≤ ((-((-(2 ^ (2 * P) : ℤ)) / I.lo) : ℤ) : ℝ) := by
      have h0 := Int.ediv_mul_le (-(2 ^ (2 * P) : ℤ)) (ne_of_gt hlo)
      have h0' : ((((-(2 ^ (2 * P) : ℤ)) / I.lo : ℤ) : ℝ)) * (I.lo : ℝ) ≤ -(2 : ℝ) ^ (2 * P) := by exact_mod_cast h0
      rw [div_le_iff₀ hl]; push_cast; linarith
    have c2 : 1 / x ≤ (2 : ℝ) ^ (2 * P) / I.lo / 2 ^ P := by
      have e : (2 : ℝ) ^ (2 * P) / I.lo / 2 ^ P = 2 ^ P / I.lo := by rw [e2]; field_simp
      rw [e, div_le_div_iff₀ hxpos hl]
      have := (div_le_iff₀ hP).1 h1; linarith
    exact le_trans c2 (div_le_div_of_nonneg_right c1 hP.le)

theorem iv_mem_sqrt {P : ℕ} {x : ℝ} {I : Iv} (hx : Iv.mem P x I) (hlo : 0 ≤ I.lo) : Iv.mem P (Real.sqrt x) (Iv.sqrt P I) := by
  obtain ⟨h1, h2⟩ := hx
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  have hl : (0 : ℝ) ≤ I.lo := by exact_mod_cast hlo
  have hx0 : 0 ≤ x := le_trans (by positivity) h1
  have hhi : 0 ≤ I.hi := by
    have := (div_le_div_iff_of_pos_right hP).1 (le_trans h1 h2); exact_mod_cast le_trans hl this
  have sq2P : Real.sqrt ((2 : ℝ) ^ P * 2 ^ P) = 2 ^ P := Real.sqrt_mul_self hP.le
  -- √(n·2^P)/2^P = √(n/2^P)
  have key : ∀ n : ℤ, 0 ≤ n → Real.sqrt ((n.toNat * 2 ^ P : ℕ) : ℝ) / 2 ^ P = Real.sqrt ((n : ℝ) / 2 ^ P) := by
    intro n hn
    have : ((n.toNat * 2 ^ P : ℕ) : ℝ) = (n : ℝ) / 2 ^ P * (2 ^ P * 2 ^ P) := by
      have hc : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by rw [← Int.cast_natCast, Int.toNat_of_nonneg hn]
      rw [Nat.cast_mul, hc]; push_cast; field_simp
    rw [this, Real.sqrt_mul (by positivity), sq2P, mul_div_cancel_right₀ _ (ne_of_gt hP)]
  constructor
  · have a1 : ((Nat.sqrt (I.lo.toNat * 2 ^ P) : ℤ) : ℝ) ≤ Real.sqrt ((I.lo.toNat * 2 ^ P : ℕ) : ℝ) := by
      rw [Int.cast_natCast]; exact Real.nat_sqrt_le_real_sqrt
    calc ((Nat.sqrt (I.lo.toNat * 2 ^ P) : ℤ) : ℝ) / 2 ^ P ≤ Real.sqrt ((I.lo.toNat * 2 ^ P : ℕ) : ℝ) / 2 ^ P :=
          div_le_div_of_nonneg_right a1 hP.le
      _ = Real.sqrt ((I.lo : ℝ) / 2 ^ P) := key _ hlo
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt h1
  · have a2 : Real.sqrt ((I.hi.toNat * 2 ^ P : ℕ) : ℝ) ≤ (((Nat.sqrt (I.hi.toNat * 2 ^ P) : ℤ) + 1 : ℤ) : ℝ) := by
      rw [Int.cast_add, Int.cast_natCast, Int.cast_one]; exact (Real.real_sqrt_lt_nat_sqrt_succ).le
    calc Real.sqrt x ≤ Real.sqrt ((I.hi : ℝ) / 2 ^ P) := Real.sqrt_le_sqrt h2
      _ = Real.sqrt ((I.hi.toNat * 2 ^ P : ℕ) : ℝ) / 2 ^ P := (key _ hhi).symm
      _ ≤ _ := div_le_div_of_nonneg_right a2 hP.le

end FiveAxioms.FC.Tab
