import FiveAxioms.FC.OpNorm
import FiveAxioms.FCDefs

/-! # FC5 (e): score-gap decomposition and the layer-2 input difference

* `bilin_split`: `uᵀ A w = ∑_r (u·α_r) s_r (w·β_r) + uᵀ (A − ∑_r α_r s_r β_rᵀ) w` (rank-`R` part computed exactly from projections).
* `bilin_tail_le`: `|uᵀ X w| ≤ c ‖u‖ ‖w‖` whenever `‖X w‖ ≤ c ‖w‖` (the op-norm certificate of FC/OpNorm).
* `nrm_add_le'`, `ln0_diff_nrm`: `‖ln0 x − ln0 y‖ ≤ ‖cent x − cent y‖/σx + ‖cent y‖ |1/σx − 1/σy|`. This is the
  `‖n_h − n_R‖` bound of `fiveax.fc.dsl` (`nu`), with `x = h1_i` (M′'s layer-1 residual) and `y = R1` (the read-off residual).
* `csm_add_row`: causal softmax is unchanged by a per-query constant, so score gaps are needed only up to a row constant. -/

open Finset

namespace FiveAxioms.FC

open FiveAxioms.X

variable {n m R : ℕ}

theorem bilin_split (u w : Fin n → ℝ) (A : Fin n → Fin n → ℝ) (α β : Fin n → Fin R → ℝ) (s : Fin R → ℝ) :
    ∑ i, ∑ j, u i * A i j * w j =
      ∑ r, (∑ i, u i * α i r) * s r * (∑ j, w j * β j r) +
        ∑ i, ∑ j, u i * (A i j - ∑ r, α i r * s r * β j r) * w j := by
  have h : ∑ r, (∑ i, u i * α i r) * s r * (∑ j, w j * β j r) = ∑ i, ∑ j, u i * (∑ r, α i r * s r * β j r) * w j := by
    have e1 : ∀ r, (∑ i, u i * α i r) * s r * (∑ j, w j * β j r) = ∑ i, ∑ j, u i * α i r * s r * β j r * w j := by
      intro r; rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    have e2 : ∀ i j, u i * (∑ r, α i r * s r * β j r) * w j = ∑ r, u i * α i r * s r * β j r * w j := by
      intro i j; rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ => by ring
    simp_rw [e1, e2]
    calc ∑ r, ∑ i, ∑ j, u i * α i r * s r * β j r * w j = ∑ i, ∑ r, ∑ j, u i * α i r * s r * β j r * w j := Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ r, u i * α i r * s r * β j r * w j := Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [h, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring

theorem bilin_tail_le (u : Fin m → ℝ) (w : Fin n → ℝ) (B : Fin m → Fin n → ℝ) (c : ℝ)
    (hX : X.nrm (fun i => ∑ j, B i j * w j) ≤ c * X.nrm w) :
    |∑ i, ∑ j, u i * B i j * w j| ≤ c * X.nrm u * X.nrm w := by
  have e : ∑ i, ∑ j, u i * B i j * w j = dotp u (fun i => ∑ j, B i j * w j) := by
    simp only [dotp, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  have h1 := dotp_le u (fun i => ∑ j, B i j * w j)
  have h2 := dotp_le (fun i => -u i) (fun i => ∑ j, B i j * w j)
  have hn : X.nrm (fun i => -u i) = X.nrm u := by simp [X.nrm]
  have hneg : dotp (fun i => -u i) (fun i => ∑ j, B i j * w j) = -dotp u (fun i => ∑ j, B i j * w j) := by
    simp [dotp, Finset.sum_neg_distrib]
  rw [hn, hneg] at h2
  have hu := nrm_nonneg' u
  have : X.nrm u * X.nrm (fun i => ∑ j, B i j * w j) ≤ c * X.nrm u * X.nrm w := by
    rw [mul_assoc, mul_comm c, mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith [hX]) hu
  rw [abs_le]; constructor <;> linarith

theorem nrm_add_le' (f g : Fin n → ℝ) : X.nrm (fun i => f i + g i) ≤ X.nrm f + X.nrm g := by
  have hf := nrm_nonneg' f; have hg := nrm_nonneg' g
  have e : X.nrm (fun i => f i + g i) ^ 2 = X.nrm f ^ 2 + 2 * dotp f g + X.nrm g ^ 2 := by
    rw [nrm_sq', nrm_sq', nrm_sq']; simp only [dotp]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have cs := dotp_le f g
  exact le_trans (le_abs_self _) (abs_le_of_sq_le_sq (by rw [e]; nlinarith) (add_nonneg hf hg))

theorem nrm_smul (a : ℝ) (f : Fin n → ℝ) : X.nrm (fun i => f i * a) = X.nrm f * |a| := by
  rw [X.nrm, X.nrm, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  congr 1; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring

theorem ln0_diff_nrm (eps : ℝ) (x y : Fin n → ℝ) (hx : 0 < sig eps x) (hy : 0 < sig eps y) :
    X.nrm (fun i => ln0 eps x i - ln0 eps y i) ≤
      X.nrm (fun i => cent x i - cent y i) / sig eps x + X.nrm (cent y) * |1 / sig eps x - 1 / sig eps y| := by
  have e : (fun i => ln0 eps x i - ln0 eps y i) =
      fun i => (cent x i - cent y i) * (1 / sig eps x) + cent y i * (1 / sig eps x - 1 / sig eps y) := by
    funext i; rw [ln0_sub eps x y i hx hy]; ring
  rw [e]
  calc _ ≤ X.nrm (fun i => (cent x i - cent y i) * (1 / sig eps x)) + X.nrm (fun i => cent y i * (1 / sig eps x - 1 / sig eps y)) :=
        nrm_add_le' _ _
    _ = _ := by
        rw [nrm_smul, nrm_smul, abs_of_pos (by positivity : 0 < 1 / sig eps x)]; ring

theorem csm_add_row {T : ℕ} (s : Fin T → Fin T → ℝ) (c : Fin T → ℝ) (i j : Fin T) :
    csm (fun i' j' => s i' j' + c i') i j = csm s i j := by
  unfold csm; split_ifs with h
  · simp_rw [Real.exp_add, ← Finset.sum_mul]
    have : 0 < Real.exp (c i) := Real.exp_pos _
    field_simp
  · rfl

end FiveAxioms.FC
