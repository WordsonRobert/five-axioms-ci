import FiveAxioms.ExplainDefs
import FiveAxioms.FC.Box

/-! # FC5 (c): the final LayerNorm, to first order with a certified remainder

For residuals `x = y + D` (network and mechanism), `σ = sig eps`, `cx = cent x`, `cy = cent y`, `cD = cx - cy`:
* `ln0_sub`: `cx/σx - cy/σy = cD/σx + cy (1/σx - 1/σy)`;
* `sig_sub_abs`: `|σx - σy| ≤ ‖cD‖ / √n`;
* `sig_sub_eq`: `σx - σy = L/(n σy) - ρ` with `L = ⟨cy, cD⟩` and
  `ρ = L (σx - σy) / (n σy (σx + σy)) - ‖cD‖² / (n (σx + σy))` (exact), hence the `rho2` bound of `fiveax.fc.dsl`. -/

open Finset

namespace FiveAxioms.FC

open FiveAxioms.X

variable {n : ℕ}

noncomputable def dotp (u v : Fin n → ℝ) : ℝ := ∑ i, u i * v i

theorem nrm_sq' (u : Fin n → ℝ) : X.nrm u ^ 2 = dotp u u := by
  rw [X.nrm, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), dotp]; exact Finset.sum_congr rfl fun i _ => by ring

theorem nrm_nonneg' (u : Fin n → ℝ) : 0 ≤ X.nrm u := Real.sqrt_nonneg _

theorem dotp_le (u v : Fin n → ℝ) : dotp u v ≤ X.nrm u * X.nrm v := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hn : X.nrm u * X.nrm v = Real.sqrt ((∑ e, u e ^ 2) * ∑ e, v e ^ 2) := by
    rw [X.nrm, X.nrm, ← Real.sqrt_mul (Finset.sum_nonneg fun e _ => sq_nonneg _)]
  rw [hn, dotp]; exact Real.le_sqrt_of_sq_le h

theorem nrm_sub_ge (u v : Fin n → ℝ) : |X.nrm u - X.nrm v| ≤ X.nrm (fun i => u i - v i) := by
  have hd := nrm_nonneg' (fun i => u i - v i)
  have e : X.nrm (fun i => u i - v i) ^ 2 = X.nrm u ^ 2 + X.nrm v ^ 2 - 2 * dotp u v := by
    rw [nrm_sq', nrm_sq', nrm_sq']; simp only [dotp]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have cs := dotp_le u v
  apply abs_le_of_sq_le_sq _ hd
  nlinarith [sq_abs (X.nrm u - X.nrm v)]

theorem ln0_sub (eps : ℝ) (x y : Fin n → ℝ) (i : Fin n) (hx : 0 < sig eps x) (hy : 0 < sig eps y) :
    ln0 eps x i - ln0 eps y i = (cent x i - cent y i) / sig eps x + cent y i * (1 / sig eps x - 1 / sig eps y) := by
  simp only [ln0]; field_simp; ring

theorem sig_sq (eps : ℝ) (heps : 0 ≤ eps) (x : Fin n → ℝ) : sig eps x ^ 2 = X.nrm (cent x) ^ 2 / n + eps := by
  rw [sig, Real.sq_sqrt (by positivity)]

theorem sig_ge (eps : ℝ) (heps : 0 ≤ eps) (_hn : 0 < n) (x : Fin n → ℝ) : X.nrm (cent x) / Real.sqrt n ≤ sig eps x := by
  rw [sig]; apply Real.le_sqrt_of_sq_le
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; linarith

theorem sig_sub_abs (eps : ℝ) (heps : 0 < eps) (hn : 0 < n) (x y : Fin n → ℝ) :
    |sig eps x - sig eps y| ≤ X.nrm (fun i => cent x i - cent y i) / Real.sqrt n := by
  have ha := nrm_nonneg' (cent x); have hb := nrm_nonneg' (cent y)
  have hsx : 0 < sig eps x := Real.sqrt_pos.2 (by positivity)
  have hsy : 0 < sig eps y := Real.sqrt_pos.2 (by positivity)
  have rn : 0 < Real.sqrt n := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have hnr : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have gx := sig_ge eps heps.le hn x; have gy := sig_ge eps heps.le hn y
  have S0 : 0 < sig eps x + sig eps y := by linarith
  have h1 : |sig eps x - sig eps y| * (sig eps x + sig eps y) =
      |X.nrm (cent x) - X.nrm (cent y)| * (X.nrm (cent x) + X.nrm (cent y)) / n := by
    rw [← abs_of_pos S0, ← abs_mul, show (sig eps x - sig eps y) * (sig eps x + sig eps y) = sig eps x ^ 2 - sig eps y ^ 2 by ring,
      sig_sq eps heps.le, sig_sq eps heps.le,
      show X.nrm (cent x) ^ 2 / n + eps - (X.nrm (cent y) ^ 2 / n + eps) =
        (X.nrm (cent x) - X.nrm (cent y)) * (X.nrm (cent x) + X.nrm (cent y)) / n by ring,
      abs_div, abs_mul, abs_of_nonneg (add_nonneg ha hb), abs_of_pos hnr]
  have hsum : (X.nrm (cent x) + X.nrm (cent y)) / Real.sqrt n ≤ sig eps x + sig eps y := by rw [add_div]; linarith
  have h2 : |X.nrm (cent x) - X.nrm (cent y)| * (X.nrm (cent x) + X.nrm (cent y)) / n ≤
      |X.nrm (cent x) - X.nrm (cent y)| / Real.sqrt n * (sig eps x + sig eps y) := by
    rw [show |X.nrm (cent x) - X.nrm (cent y)| * (X.nrm (cent x) + X.nrm (cent y)) / (n : ℝ) =
      |X.nrm (cent x) - X.nrm (cent y)| / Real.sqrt n * ((X.nrm (cent x) + X.nrm (cent y)) / Real.sqrt n) by
        rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg _)]]
    exact mul_le_mul_of_nonneg_left hsum (div_nonneg (abs_nonneg _) rn.le)
  have key : |sig eps x - sig eps y| ≤ |X.nrm (cent x) - X.nrm (cent y)| / Real.sqrt n :=
    le_of_mul_le_mul_right (h1 ▸ h2) S0
  exact key.trans (div_le_div_of_nonneg_right (nrm_sub_ge _ _) rn.le)

theorem sig_sub_eq (eps : ℝ) (heps : 0 < eps) (hn : 0 < n) (x y : Fin n → ℝ) :
    let L := dotp (cent y) (fun i => cent x i - cent y i)
    let Q := X.nrm (fun i => cent x i - cent y i) ^ 2
    sig eps x - sig eps y = L / (n * sig eps y) -
      (L * (sig eps x - sig eps y) / (n * sig eps y * (sig eps x + sig eps y)) - Q / (n * (sig eps x + sig eps y))) := by
  intro L Q
  have hsx : 0 < sig eps x := Real.sqrt_pos.2 (by positivity)
  have hsy : 0 < sig eps y := Real.sqrt_pos.2 (by positivity)
  have hnr : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have S0 : 0 < sig eps x + sig eps y := by linarith
  have ex : X.nrm (cent x) ^ 2 = X.nrm (cent y) ^ 2 + 2 * L + Q := by
    simp only [L, Q]; rw [nrm_sq', nrm_sq', nrm_sq']; simp only [dotp]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have sq : (sig eps x - sig eps y) * (sig eps x + sig eps y) = (2 * L + Q) / n := by
    rw [show (sig eps x - sig eps y) * (sig eps x + sig eps y) = sig eps x ^ 2 - sig eps y ^ 2 by ring,
      sig_sq eps heps.le, sig_sq eps heps.le, ex]; ring
  have hs : sig eps x - sig eps y = (2 * L + Q) / (n * (sig eps x + sig eps y)) := by
    rw [eq_div_iff (by positivity)]
    calc (sig eps x - sig eps y) * (n * (sig eps x + sig eps y)) = n * ((sig eps x - sig eps y) * (sig eps x + sig eps y)) := by ring
      _ = 2 * L + Q := by rw [sq]; field_simp
  calc sig eps x - sig eps y = (2 * L + Q) / (n * (sig eps x + sig eps y)) := hs
    _ = _ := by field_simp; ring

end FiveAxioms.FC
