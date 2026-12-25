import FiveAxioms.FC.LNf

/-! # FC5 (d): operator-norm certificates without square roots

`c² I - Xᵀ X = L Lᵀ + M` with `M` symmetric and diagonally dominant (`∑_{j≠i} |M_ij| ≤ M_ii`) gives `‖X v‖ ≤ c ‖v‖`.
All three matrices are rational (dyadic) in FC6, so the identity and the dominance check are exact kernel computations; this
replaces the interval Cholesky of `fiveax.fc.iv.opnorm_cert` in the Lean certificate. -/

open Finset

namespace FiveAxioms.FC

variable {m n r : ℕ}

/-- Quadratic form `vᵀ M v`. -/
noncomputable def qf (M : Fin n → Fin n → ℝ) (v : Fin n → ℝ) : ℝ := ∑ i, ∑ j, v i * M i j * v j

theorem qf_diagdom_nonneg (M : Fin n → Fin n → ℝ) (hs : ∀ i j, M i j = M j i)
    (hd : ∀ i, ∑ j ∈ univ.erase i, |M i j| ≤ M i i) (v : Fin n → ℝ) : 0 ≤ qf M v := by
  -- v_i M_ij v_j ≥ -|M_ij| (v_i² + v_j²)/2 off the diagonal
  have off : ∀ i j, j ≠ i → -(|M i j| * (v i ^ 2 + v j ^ 2) / 2) ≤ v i * M i j * v j := by
    intro i j _
    have h1 : |v i * M i j * v j| ≤ |M i j| * (v i ^ 2 + v j ^ 2) / 2 := by
      rw [abs_mul, abs_mul]
      have := two_mul_le_add_sq |v i| |v j|
      rw [sq_abs, sq_abs] at this
      nlinarith [abs_nonneg (M i j), abs_nonneg (v i), abs_nonneg (v j)]
    exact (abs_le.1 h1).1
  have row : ∀ i, ∑ j, v i * M i j * v j ≥
      v i * M i i * v i - ∑ j ∈ univ.erase i, |M i j| * (v i ^ 2 + v j ^ 2) / 2 := by
    intro i
    rw [← Finset.add_sum_erase _ _ (mem_univ i)]
    have : ∑ j ∈ univ.erase i, -(|M i j| * (v i ^ 2 + v j ^ 2) / 2) ≤ ∑ j ∈ univ.erase i, v i * M i j * v j :=
      Finset.sum_le_sum fun j hj => off i j (Finset.ne_of_mem_erase hj)
    rw [Finset.sum_neg_distrib] at this; linarith
  -- ∑_i ∑_{j≠i} |M_ij| (v_i² + v_j²)/2 = ∑_i v_i² ∑_{j≠i} |M_ij|  (symmetry)
  have sym : ∑ i, ∑ j ∈ univ.erase i, |M i j| * (v i ^ 2 + v j ^ 2) / 2 = ∑ i, v i ^ 2 * ∑ j ∈ univ.erase i, |M i j| := by
    have e1 : ∀ i, ∑ j ∈ univ.erase i, |M i j| * (v i ^ 2 + v j ^ 2) / 2 =
        (∑ j ∈ univ.erase i, |M i j| * v i ^ 2) / 2 + (∑ j ∈ univ.erase i, |M i j| * v j ^ 2) / 2 := by
      intro i; rw [← add_div, ← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [e1]; rw [Finset.sum_add_distrib]
    -- swap the second double sum
    have sw : ∑ i, (∑ j ∈ univ.erase i, |M i j| * v j ^ 2) / 2 = ∑ i, (∑ j ∈ univ.erase i, |M i j| * v i ^ 2) / 2 := by
      rw [← Finset.sum_div, ← Finset.sum_div]; congr 1
      have h : ∀ i, ∑ j ∈ univ.erase i, |M i j| * v j ^ 2 = ∑ j, if j = i then 0 else |M i j| * v j ^ 2 := by
        intro i; rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
        exact Finset.sum_congr (by ext j; simp [and_comm]) fun _ _ => rfl
      have h' : ∀ i, ∑ j ∈ univ.erase i, |M i j| * v i ^ 2 = ∑ j, if j = i then 0 else |M j i| * v i ^ 2 := by
        intro i; rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
        exact Finset.sum_congr (by ext j; simp [and_comm]) fun j _ => by rw [hs]
      simp_rw [h, h']; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        by_cases hij : j = i
        · subst hij; simp
        · rw [if_neg hij, if_neg (Ne.symm hij)]
    rw [sw, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_div, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  have : ∑ i, (v i * M i i * v i - ∑ j ∈ univ.erase i, |M i j| * (v i ^ 2 + v j ^ 2) / 2) ≥ 0 := by
    rw [Finset.sum_sub_distrib, sym, ← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun i _ => by nlinarith [hd i, sq_nonneg (v i)]
  exact le_trans this (Finset.sum_le_sum fun i _ => row i)

theorem quad_gram (B : Fin m → Fin n → ℝ) (v : Fin n → ℝ) :
    ∑ i, ∑ j, v i * (∑ k, B k i * B k j) * v j = ∑ k, (∑ j, B k j * v j) ^ 2 := by
  have r : ∀ k, (∑ j, B k j * v j) ^ 2 = ∑ i, ∑ j, B k i * v i * (B k j * v j) := fun k => by rw [sq, Finset.sum_mul_sum]
  simp_rw [r]
  calc ∑ i, ∑ j, v i * (∑ k, B k i * B k j) * v j = ∑ i, ∑ j, ∑ k, B k i * v i * (B k j * v j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ i, ∑ k, ∑ j, B k i * v i * (B k j * v j) := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, B k i * v i * (B k j * v j) := Finset.sum_comm

/-- `‖A v‖ ≤ c ‖v‖` from `c² δ - AᵀA = L Lᵀ + M` with `M` symmetric and diagonally dominant. -/
theorem opnorm_of_cert (A : Fin m → Fin n → ℝ) (L : Fin n → Fin r → ℝ) (M : Fin n → Fin n → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hid : ∀ i j, (if i = j then c ^ 2 else 0) - ∑ k, A k i * A k j = ∑ k, L i k * L j k + M i j)
    (hs : ∀ i j, M i j = M j i) (hd : ∀ i, ∑ j ∈ univ.erase i, |M i j| ≤ M i i) (v : Fin n → ℝ) :
    X.nrm (fun k => ∑ j, A k j * v j) ≤ c * X.nrm v := by
  have hM := qf_diagdom_nonneg M hs hd v
  have hL : 0 ≤ ∑ k, (∑ i, L i k * v i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have a1 : ∑ i, ∑ j, v i * (if i = j then c ^ 2 else 0) * v j = c ^ 2 * ∑ i, v i ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]; simp; ring
  have tot : ∑ i, ∑ j, v i * ((if i = j then c ^ 2 else 0) - ∑ k, A k i * A k j) * v j =
      ∑ i, ∑ j, v i * (∑ k, L i k * L j k + M i j) * v j :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hid]
  simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib, mul_add, add_mul, Finset.sum_add_distrib] at tot
  rw [a1, quad_gram A v, quad_gram (fun k i => L i k) v] at tot
  have key : ∑ k, (∑ j, A k j * v j) ^ 2 ≤ c ^ 2 * ∑ i, v i ^ 2 := by unfold qf at hM; linarith
  rw [X.nrm, X.nrm, ← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c)]
  exact Real.sqrt_le_sqrt key

end FiveAxioms.FC
