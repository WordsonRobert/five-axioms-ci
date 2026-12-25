import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.ODE.DiscreteGronwall

/-! # Rank-one deletion, representer identity, and divergence of two training runs -/

open Finset Matrix

namespace FiveAxioms

/-- **Sherman–Morrison** (deletion form): removing the rank-one term `x yᵀ` from `A`. -/
theorem sherman_morrison_sub {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : IsUnit A.det) (x y : n → ℝ) (h : 1 - y ⬝ᵥ A⁻¹ *ᵥ x ≠ 0) :
    (A - vecMulVec x y) * (A⁻¹ + (1 - y ⬝ᵥ A⁻¹ *ᵥ x)⁻¹ • vecMulVec (A⁻¹ *ᵥ x) (y ᵥ* A⁻¹)) = 1 := by
  set c := y ⬝ᵥ A⁻¹ *ᵥ x with hc
  have e1 : A * vecMulVec (A⁻¹ *ᵥ x) (y ᵥ* A⁻¹) = vecMulVec x (y ᵥ* A⁻¹) := by
    rw [mul_vecMulVec, mulVec_mulVec, mul_nonsing_inv _ hA, one_mulVec]
  have e2 : vecMulVec x y * A⁻¹ = vecMulVec x (y ᵥ* A⁻¹) := by rw [vecMulVec_mul]
  have e3 : vecMulVec x y * vecMulVec (A⁻¹ *ᵥ x) (y ᵥ* A⁻¹) = c • vecMulVec x (y ᵥ* A⁻¹) := by
    ext i j
    rw [vecMulVec_mul_vecMulVec, Matrix.smul_apply, vecMulVec_apply, vecMulVec_apply, smul_eq_mul,
      Pi.smul_apply, smul_eq_mul]
    ring
  rw [sub_mul, mul_add, mul_add, mul_nonsing_inv _ hA, mul_smul_comm, mul_smul_comm, e1, e2, e3,
    smul_smul]
  have h1 : (1 - c)⁻¹ - (1 - c)⁻¹ * c = 1 := by field_simp
  generalize vecMulVec x (y ᵥ* A⁻¹) = V
  have h2 : (1 - c)⁻¹ • V = V + ((1 - c)⁻¹ * c) • V := by
    calc (1 - c)⁻¹ • V = (1 + (1 - c)⁻¹ * c) • V := by congr 1; linarith
      _ = _ := by rw [add_smul, one_smul]
  rw [h2]; abel

/-- **T2.6.** Exact leave-documents-out ridge regression. `A = XᵀX + nλI` with `A w = b`; the
deleted block has design `D` and targets `y`; `u` solves the `|d| × |d|` system `(I - H) u = r`. -/
theorem exact_loo_ridge {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} (hA : IsUnit A.det) (D : Matrix m n ℝ) (hB : IsUnit (A - Dᵀ * D).det)
    {b w w' : n → ℝ} {y u : m → ℝ} (hw : A *ᵥ w = b) (hw' : (A - Dᵀ * D) *ᵥ w' = b - Dᵀ *ᵥ y)
    (hu : u - (D * A⁻¹ * Dᵀ) *ᵥ u = D *ᵥ w - y) : w' = w + A⁻¹ *ᵥ (Dᵀ *ᵥ u) := by
  have h1 : (A - Dᵀ * D) *ᵥ (w + A⁻¹ *ᵥ (Dᵀ *ᵥ u)) = b - Dᵀ *ᵥ y := by
    have e1 : A *ᵥ (A⁻¹ *ᵥ (Dᵀ *ᵥ u)) = Dᵀ *ᵥ u := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hA, one_mulVec]
    have e2 : D *ᵥ (A⁻¹ *ᵥ (Dᵀ *ᵥ u)) = (D * A⁻¹ * Dᵀ) *ᵥ u := by
      simp only [mulVec_mulVec, Matrix.mul_assoc]
    have e3 : (D * A⁻¹ * Dᵀ) *ᵥ u = u - (D *ᵥ w - y) := by rw [← hu]; abel
    rw [sub_mulVec, mulVec_add, hw, e1, ← mulVec_mulVec, mulVec_add, e2, e3]
    simp only [mulVec_add, mulVec_sub]
    abel
  have h2 := congrArg ((A - Dᵀ * D)⁻¹ *ᵥ ·) (hw'.trans h1.symm)
  simpa [mulVec_mulVec, nonsing_inv_mul _ hB] using h2

/-- **Representer identity**: a stationary point of an ℓ²-regularised loss is an explicit
combination of the training features. -/
theorem representer {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    {lam : ℝ} (hl : lam ≠ 0) (x : ι → E) (c : ι → ℝ) {w : E}
    (h : ∑ i, c i • x i + lam • w = 0) : w = ∑ i, (-(c i) / lam) • x i := by
  have h1 : lam • w = -∑ i, c i • x i := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact h
  calc w = lam⁻¹ • (lam • w) := by rw [smul_smul, inv_mul_cancel₀ hl, one_smul]
    _ = _ := by
      rw [h1, smul_neg, smul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [smul_smul, ← neg_smul]; congr 1; ring

/-- **Trajectory divergence.** Two iterations `θ, θ'` of update maps `Φ, Ψ` (full data / one
document deleted) from a common start. If `Φ t` is `(1 + c t)`-Lipschitz and the maps differ by at
most `b t` along `θ'`, the runs stay within the Grönwall bound. -/
theorem trajectory_divergence {E : Type*} [NormedAddCommGroup E] {Φ Ψ : ℕ → E → E} {b c : ℕ → ℝ}
    {θ θ' : ℕ → E} (hθ : ∀ t, θ (t + 1) = Φ t (θ t)) (hθ' : ∀ t, θ' (t + 1) = Ψ t (θ' t))
    (hinit : θ 0 = θ' 0) (hc : ∀ t, 0 ≤ c t) (hb : ∀ t, 0 ≤ b t)
    (hlip : ∀ t x y, ‖Φ t x - Φ t y‖ ≤ (1 + c t) * ‖x - y‖)
    (hdiff : ∀ t, ‖Φ t (θ' t) - Ψ t (θ' t)‖ ≤ b t) (n : ℕ) :
    ‖θ n - θ' n‖ ≤ (∑ k ∈ range n, b k) * Real.exp (∑ k ∈ range n, c k) := by
  have step : ∀ t ≥ 0, ‖θ (t + 1) - θ' (t + 1)‖ ≤ (1 + c t) * ‖θ t - θ' t‖ + b t := by
    intro t _
    rw [hθ, hθ', ← sub_add_sub_cancel (Φ t (θ t)) (Φ t (θ' t)) (Ψ t (θ' t))]
    exact (norm_add_le _ _).trans (add_le_add (hlip t _ _) (hdiff t))
  have := discrete_gronwall (u := fun t => ‖θ t - θ' t‖) (n₀ := 0) (norm_nonneg _) step
    (fun t _ => hc t) (fun t _ => hb t) (Nat.zero_le n)
  simpa [hinit, Nat.Ico_zero_eq_range] using this

end FiveAxioms
