import FiveAxioms.FC.LP

/-! # FC5 (b): closed-form attention box

For positive weights `e` in a box `[l, u]` (`e_j = exp(s_j + δ_j - c)` with score intervals), the normalised weight
`e_j / ∑ e` lies in `[l_j / (l_j + ∑_{k≠j} u_k), u_j / (u_j + ∑_{k≠j} l_k)]`. This is `hiA`/`loA` of `fiveax.fc.dsl.E_dsl`
(written there as `u_j / (u_j + ∑ l - l_j)`). -/

open Finset

namespace FiveAxioms.FC

variable {ι : Type*} [DecidableEq ι]

theorem ratio_split (s : Finset ι) (e : ι → ℝ) (j : ι) (hj : j ∈ s) : ∑ k ∈ s, e k = e j + ∑ k ∈ s.erase j, e k :=
  (Finset.add_sum_erase s e hj).symm

theorem box_upper (s : Finset ι) (e l u : ι → ℝ) (hl : ∀ k ∈ s, 0 < l k) (he : ∀ k ∈ s, l k ≤ e k ∧ e k ≤ u k) (j : ι) (hj : j ∈ s) :
    e j / ∑ k ∈ s, e k ≤ u j / (u j + ∑ k ∈ s.erase j, l k) := by
  have epos : ∀ k ∈ s, 0 < e k := fun k hk => lt_of_lt_of_le (hl k hk) (he k hk).1
  have R0 : 0 ≤ ∑ k ∈ s.erase j, l k := Finset.sum_nonneg fun k hk => (hl k (Finset.mem_of_mem_erase hk)).le
  have Rle : ∑ k ∈ s.erase j, l k ≤ ∑ k ∈ s.erase j, e k := Finset.sum_le_sum fun k hk => (he k (Finset.mem_of_mem_erase hk)).1
  have ej := epos j hj; have uj : 0 < u j := lt_of_lt_of_le ej (he j hj).2
  have Re0 : 0 ≤ ∑ k ∈ s.erase j, e k := Finset.sum_nonneg fun k hk => (epos k (Finset.mem_of_mem_erase hk)).le
  rw [ratio_split s e j hj, div_le_div_iff₀ (by linarith) (by linarith)]
  have h1 := (he j hj).2
  nlinarith [mul_le_mul_of_nonneg_left Rle uj.le, mul_le_mul_of_nonneg_right h1 R0]

theorem box_lower (s : Finset ι) (e l u : ι → ℝ) (hl : ∀ k ∈ s, 0 < l k) (he : ∀ k ∈ s, l k ≤ e k ∧ e k ≤ u k) (j : ι) (hj : j ∈ s) :
    l j / (l j + ∑ k ∈ s.erase j, u k) ≤ e j / ∑ k ∈ s, e k := by
  have epos : ∀ k ∈ s, 0 < e k := fun k hk => lt_of_lt_of_le (hl k hk) (he k hk).1
  have Re0 : 0 ≤ ∑ k ∈ s.erase j, e k := Finset.sum_nonneg fun k hk => (epos k (Finset.mem_of_mem_erase hk)).le
  have Rle : ∑ k ∈ s.erase j, e k ≤ ∑ k ∈ s.erase j, u k := Finset.sum_le_sum fun k hk => (he k (Finset.mem_of_mem_erase hk)).2
  have ej := epos j hj; have lj := hl j hj
  have Ru0 : 0 ≤ ∑ k ∈ s.erase j, u k := le_trans Re0 Rle
  rw [ratio_split s e j hj, div_le_div_iff₀ (by linarith) (by linarith)]
  have h1 := (he j hj).1
  nlinarith [mul_le_mul_of_nonneg_left Rle lj.le, mul_le_mul_of_nonneg_right h1 Re0]

/-- Exponential weights from score intervals: `s_j + lo_j ≤ z_j ≤ s_j + hi_j` gives the box for `exp (z_j - c)`. -/
theorem exp_box (z s lo hi : ℝ) (c : ℝ) (h1 : s + lo ≤ z) (h2 : z ≤ s + hi) :
    Real.exp (s + lo - c) ≤ Real.exp (z - c) ∧ Real.exp (z - c) ≤ Real.exp (s + hi - c) :=
  ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith)⟩

end FiveAxioms.FC
