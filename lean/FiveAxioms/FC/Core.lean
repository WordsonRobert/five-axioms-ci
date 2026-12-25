import FiveAxioms.FC.Score

/-! # FC5 (f), part 1: the joint first-order identity behind FC-DEF-E

Network and M′₂ residuals at a query share the layer-1 residual `y0 = h1_i` and differ only in attention weights over the same values
`V_j` (exact layer-2 values): `x = y0 + ∑ a_j V_j`, `y = y0 + ∑ a'_j V_j`. For any readout rows `r_t` (in FC-T5:
`r_t = g_f ⊙ (U_{·t} − mean_z U_{·z})`),

  `σx · ∑_e r_te (ln0 x − ln0 y)_e = ∑_j (a_j − a'_j) (r_t·cent V_j − m_t g_j / (n σy)) + m_t ρ`,

with `m_t = r_t·cent y / σy`, `g_j = cent y · cent V_j` and `ρ` the exact remainder of `sig_sub_eq`. This is `G_t σx` of
`fiveax.fc.dsl` (`wv = vh − m g/(d σy)`, `rho2`). -/

open Finset

namespace FiveAxioms.FC

open FiveAxioms.X

variable {n T K : ℕ}

/-- `y0 + ∑_j a_j V_j`. -/
def mix (y0 : Fin n → ℝ) (V : Fin T → Fin n → ℝ) (a : Fin T → ℝ) : Fin n → ℝ := fun e => y0 e + ∑ j, a j * V j e

theorem mean_mix (y0 : Fin n → ℝ) (V : Fin T → Fin n → ℝ) (a : Fin T → ℝ) :
    mean (mix y0 V a) = mean y0 + ∑ j, a j * mean (V j) := by
  simp only [mean, mix, Finset.sum_add_distrib]
  rw [add_div]; congr 1
  simp_rw [Finset.sum_div, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

theorem cent_mix_sub (y0 : Fin n → ℝ) (V : Fin T → Fin n → ℝ) (a a' : Fin T → ℝ) (e : Fin n) :
    cent (mix y0 V a) e - cent (mix y0 V a') e = ∑ j, (a j - a' j) * cent (V j) e := by
  simp only [cent, mean_mix, mix]
  have : ∑ j, (a j - a' j) * (V j e - mean (V j)) =
      (∑ j, a j * V j e - ∑ j, a' j * V j e) - (∑ j, a j * mean (V j) - ∑ j, a' j * mean (V j)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]; ring

theorem core_identity (eps : ℝ) (heps : 0 < eps) (hn : 0 < n) (y0 : Fin n → ℝ) (V : Fin T → Fin n → ℝ) (a a' : Fin T → ℝ)
    (r : Fin n → ℝ) :
    let x := mix y0 V a
    let y := mix y0 V a'
    let m := (∑ e, r e * cent y e) / sig eps y
    let g := fun j => ∑ e, cent y e * cent (V j) e
    let L := dotp (cent y) (fun e => cent x e - cent y e)
    let Q := X.nrm (fun e => cent x e - cent y e) ^ 2
    let ρ := L * (sig eps x - sig eps y) / (n * sig eps y * (sig eps x + sig eps y)) - Q / (n * (sig eps x + sig eps y))
    sig eps x * ∑ e, r e * (ln0 eps x e - ln0 eps y e) =
      ∑ j, (a j - a' j) * (∑ e, r e * cent (V j) e - m * g j / (n * sig eps y)) + m * ρ := by
  intro x y m g L Q ρ
  have hsx : 0 < sig eps x := Real.sqrt_pos.2 (by positivity)
  have hsy : 0 < sig eps y := Real.sqrt_pos.2 (by positivity)
  have hnr : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hD : ∀ e, cent x e - cent y e = ∑ j, (a j - a' j) * cent (V j) e := cent_mix_sub y0 V a a'
  -- left side: r·cD + (r·cy)(1 - σx/σy)
  have lhs : sig eps x * ∑ e, r e * (ln0 eps x e - ln0 eps y e) =
      ∑ e, r e * (cent x e - cent y e) - m * (sig eps x - sig eps y) := by
    have : ∀ e, ln0 eps x e - ln0 eps y e = (cent x e - cent y e) / sig eps x + cent y e * (1 / sig eps x - 1 / sig eps y) :=
      fun e => ln0_sub eps x y e hsx hsy
    simp_rw [this]; simp only [m]
    rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    field_simp; ring
  -- σx − σy = L/(nσy) − ρ
  have hsig := sig_sub_eq eps heps hn x y
  simp only at hsig
  -- r·cD and L as sums over keys
  have hrD : ∑ e, r e * (cent x e - cent y e) = ∑ j, (a j - a' j) * ∑ e, r e * cent (V j) e := by
    simp_rw [hD, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e _ => by ring
  have hL : L = ∑ j, (a j - a' j) * g j := by
    simp only [L, g, dotp]; simp_rw [hD, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e _ => by ring
  rw [lhs, hrD, hsig]
  have hrhs : ∑ j, (a j - a' j) * (∑ e, r e * cent (V j) e - m * g j / (n * sig eps y)) =
      ∑ j, (a j - a' j) * ∑ e, r e * cent (V j) e - m * L / (n * sig eps y) := by
    rw [hL, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hrhs]; simp only [ρ, L, Q]; ring

end FiveAxioms.FC
