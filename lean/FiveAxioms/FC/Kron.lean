import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # FC7: Kronecker dot products (generic)

With base `B ≥ 1`, `A = Σ_k a_k B^k` and `R = Σ_k m_k B^(n−1−k)`, if `n² · max a · max m < B` then the digit of `A·R` at
position `n − 1` is the dot product `Σ_k a_k m_k`. The kernel then evaluates a whole dot product as one multiplication. -/

namespace FiveAxioms.FC.Kr

open Finset

/-- the three-way split of a double sum over `range n × range n` by the sign of `k' − k`. -/
theorem split3 (n : ℕ) (T : ℕ → ℕ → ℕ) :
    ∑ k' ∈ range n, ∑ k ∈ range n, T k' k =
      (∑ k' ∈ range n, ∑ k ∈ range n, if k' < k then T k' k else 0) + (∑ k ∈ range n, T k k) +
        ∑ k' ∈ range n, ∑ k ∈ range n, if k < k' then T k' k else 0 := by
  have hpt : ∀ k' k, T k' k = (if k' < k then T k' k else 0) + (if k' = k then T k' k else 0) + (if k < k' then T k' k else 0) := by
    intro k' k
    rcases lt_trichotomy k' k with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · subst h; simp
    · simp [h, h.ne', not_lt.2 h.le]
  have hmid : ∑ k' ∈ range n, ∑ k ∈ range n, (if k' = k then T k' k else 0) = ∑ k ∈ range n, T k k := by
    refine sum_congr rfl fun k' hk' => ?_
    rw [sum_ite_eq]; simp [hk']
  rw [← hmid, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k' _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => hpt k' k

theorem kron (B n C C' : ℕ) (a m : ℕ → ℕ) (hB : 1 ≤ B) (ha : ∀ k < n, a k ≤ C) (hm : ∀ k < n, m k ≤ C')
    (hC : n * n * C * C' < B) :
    ((∑ k ∈ range n, a k * B ^ k) * (∑ k ∈ range n, m k * B ^ (n - 1 - k))) / B ^ (n - 1) % B =
      ∑ k ∈ range n, a k * m k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set T : ℕ → ℕ → ℕ := fun k' k => a k' * m k * B ^ (k' + (n - 1 - k)) with hT
  have hprod : (∑ k ∈ range n, a k * B ^ k) * (∑ k ∈ range n, m k * B ^ (n - 1 - k)) =
      ∑ k' ∈ range n, ∑ k ∈ range n, T k' k := by
    rw [sum_mul_sum]
    refine sum_congr rfl fun k' _ => sum_congr rfl fun k _ => ?_
    simp only [hT, pow_add]; ring
  rw [hprod, split3]
  set Lo := ∑ k' ∈ range n, ∑ k ∈ range n, if k' < k then T k' k else 0 with hLo
  set Hi := ∑ k' ∈ range n, ∑ k ∈ range n, if k < k' then T k' k else 0 with hHi
  have hmid : ∑ k ∈ range n, T k k = (∑ k ∈ range n, a k * m k) * B ^ (n - 1) := by
    rw [sum_mul]; refine sum_congr rfl fun k hk => ?_
    have hk := mem_range.1 hk
    simp only [hT]; congr 2; omega
  -- the lower part is below `B^(n−1)`
  have hLo_lt : Lo < B ^ (n - 1) := by
    rcases Nat.lt_or_ge n 2 with h1 | h2
    · have : Lo = 0 := by
        simp only [hLo]
        refine sum_eq_zero fun k' hk' => sum_eq_zero fun k hk => ?_
        have := mem_range.1 hk'; have := mem_range.1 hk
        simp only [show ¬ k' < k by omega, ite_false]
      rw [this]; exact pow_pos hB _
    · have hterm : ∀ k' ∈ range n, ∀ k ∈ range n, (if k' < k then T k' k else 0) ≤ C * C' * B ^ (n - 2) := by
        intro k' hk' k hk
        split_ifs with h
        · have hk := mem_range.1 hk
          simp only [hT]
          refine Nat.mul_le_mul (Nat.mul_le_mul (ha k' (by omega)) (hm k hk)) (Nat.pow_le_pow_right hB (by omega))
        · exact Nat.zero_le _
      have hsum : Lo ≤ n * n * C * C' * B ^ (n - 2) := by
        calc Lo ≤ ∑ k' ∈ range n, ∑ k ∈ range n, C * C' * B ^ (n - 2) :=
              sum_le_sum fun k' hk' => sum_le_sum fun k hk => hterm k' hk' k hk
          _ = n * n * C * C' * B ^ (n - 2) := by simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_id]; ring
      have hp : 0 < B ^ (n - 2) := pow_pos hB _
      calc Lo ≤ n * n * C * C' * B ^ (n - 2) := hsum
        _ < B * B ^ (n - 2) := Nat.mul_lt_mul_of_pos_right hC hp
        _ = B ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  -- the upper part is a multiple of `B^n`
  have hHi : B ^ n ∣ Hi := by
    refine dvd_sum fun k' hk' => dvd_sum fun k hk => ?_
    split_ifs with h
    · have hk := mem_range.1 hk; have hk' := mem_range.1 hk'
      simp only [hT]
      refine Dvd.dvd.mul_left (pow_dvd_pow B (by omega)) _
    · exact dvd_zero _
  obtain ⟨H, hH⟩ := hHi
  have hBn : B ^ n = B ^ (n - 1) * B := by rw [← pow_succ]; congr 1; omega
  have hD : 0 < B ^ (n - 1) := pow_pos hB _
  have hmidlt : ∑ k ∈ range n, a k * m k < B := by
    calc ∑ k ∈ range n, a k * m k ≤ ∑ k ∈ range n, C * C' :=
          sum_le_sum fun k hk => Nat.mul_le_mul (ha k (mem_range.1 hk)) (hm k (mem_range.1 hk))
      _ = n * C * C' := by simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_id]; ring
      _ ≤ n * n * C * C' := by
          have : n * C * C' ≤ n * n * C * C' := by
            calc n * C * C' = 1 * n * C * C' := by ring
              _ ≤ n * n * C * C' := by gcongr; omega
          exact this
      _ < B := hC
  rw [hmid, hH, hBn]
  have : Lo + (∑ k ∈ range n, a k * m k) * B ^ (n - 1) + B ^ (n - 1) * B * H =
      Lo + B ^ (n - 1) * ((∑ k ∈ range n, a k * m k) + B * H) := by ring
  rw [this, Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hLo_lt, zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hmidlt]

/-- digit `k` of `x` in base `B`. -/
def dg (B x k : ℕ) : ℕ := x / B ^ k % B

theorem dg_succ (B x k : ℕ) : dg B (x / B) k = dg B x (k + 1) := by
  simp only [dg, Nat.div_div_eq_div_mul, pow_succ']

/-- base-`B` expansion of `x < B^n`. -/
theorem digits_sum (B : ℕ) (hB : 1 ≤ B) : ∀ (n x : ℕ), x < B ^ n → x = ∑ k ∈ range n, dg B x k * B ^ k
  | 0, x, hx => by simp at hx; simp [hx]
  | n + 1, x, hx => by
    have hq : x / B < B ^ n := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; rwa [← pow_succ]
    have ih := digits_sum B hB n (x / B) hq
    rw [sum_range_succ']
    simp only [dg_succ] at ih
    have h0 : dg B x 0 = x % B := by simp [dg]
    rw [h0, pow_zero, mul_one]
    have : ∑ k ∈ range n, dg B x (k + 1) * B ^ (k + 1) = B * ∑ k ∈ range n, dg B x (k + 1) * B ^ k := by
      rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    rw [this, ← ih]; exact (Nat.div_add_mod' x B).symm.trans (by ring)

/-- **Kronecker dot of two packed literals**: the digit at `n − 1` of `L·R` is `Σ_k L_k R_(n−1−k)`. -/
theorem kdot (B n C C' L R : ℕ) (hB : 1 ≤ B) (hL : L < B ^ n) (hR : R < B ^ n) (ha : ∀ k < n, dg B L k ≤ C)
    (hm : ∀ k < n, dg B R k ≤ C') (hC : n * n * C * C' < B) :
    L * R / B ^ (n - 1) % B = ∑ k ∈ range n, dg B L k * dg B R (n - 1 - k) := by
  have eL := digits_sum B hB n L hL
  have eR := digits_sum B hB n R hR
  have eR' : R = ∑ k ∈ range n, dg B R (n - 1 - k) * B ^ (n - 1 - k) := by
    exact eR.trans (sum_range_reflect (fun k => dg B R k * B ^ k) n).symm
  conv_lhs => rw [eL, eR']
  exact kron B n C C' (dg B L) (fun k => dg B R (n - 1 - k)) hB ha (fun k hk => hm _ (by omega)) hC

end FiveAxioms.FC.Kr
