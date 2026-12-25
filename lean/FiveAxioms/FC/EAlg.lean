import FiveAxioms.FCDefs

/-! # FC6: the nEt2 algebra. The rank-r query tail through the keys, `g2 ⊙ Wk2 (Q2 − q_tok − q_pos − Er)`, equals the
double-centred LN2 grid `nZ` times a fixed matrix `Mr` (the `b2` terms cancel). Real algebra only. -/

open Finset

namespace FiveAxioms.FC.Tab

open FiveAxioms.X

variable (θ : L2W 8 63 64) (V : Fin 64 → Fin 16 → ℚ)

/-- `ln0(R1(a, b, i))`. -/
noncomputable def nA (a b : Fin 8) (i : Fin 63) : Fin 64 → ℝ := ln0 lnEps (θ.R1 a b i)

/-- `Q2 − q_tok − q_pos`. -/
noncomputable def Dq (a b : Fin 8) (i : Fin 63) (f : Fin 64) : ℝ := θ.Q2 a b i f - θ.qtok b f - θ.qpos i f

/-- `Q2 − qM2 = (Q2 − q_tok − q_pos) − Er` (FCDefs `qM2`). -/
noncomputable def EtV (a b : Fin 8) (i : Fin 63) (f : Fin 64) : ℝ :=
  Dq θ a b i f - ∑ k, (∑ g, Dq θ a b i g * (V g k : ℝ)) * (V f k : ℝ)

/-- the key-side image `g2 ⊙ Wk2 (Q2 − qM2)`: `(Q2 − qM2) · LN2(x) Wk2 = Σ_c ln0(x)_c · vEt_c + const`. -/
noncomputable def vEt (a b : Fin 8) (i : Fin 63) (c : Fin 64) : ℝ := (θ.g2 c : ℝ) * ∑ f, (θ.Wk2 c f : ℝ) * EtV θ V a b i f

/-- the double-centred LN2 grid. -/
noncomputable def nZ (a b : Fin 8) (i : Fin 63) (e : Fin 64) : ℝ :=
  nA θ a b i e - (∑ a', ∑ i', nA θ a' b i' e) / 504 - (∑ a', ∑ b', nA θ a' b' i e) / 64 +
    (∑ a', ∑ b', ∑ i', nA θ a' b' i' e) / 4032

/-- `α e f = g2_e Wq2_ef / 8`. -/
noncomputable def alQ (e f : Fin 64) : ℝ := (θ.g2 e : ℝ) * (θ.Wq2 e f : ℝ) / 8

/-- the fixed matrix: `vEt = nZ · Mr`. -/
noncomputable def Mr (e c : Fin 64) : ℝ :=
  (θ.g2 c : ℝ) * ∑ f, (θ.Wk2 c f : ℝ) * (alQ θ e f - ∑ k, (∑ g, alQ θ e g * (V g k : ℝ)) * (V f k : ℝ))

theorem sqrt64 : Real.sqrt ((64 : ℕ) : ℝ) = 8 := by
  rw [show ((64 : ℕ) : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem Q2_lin (a b : Fin 8) (i : Fin 63) (f : Fin 64) :
    θ.Q2 a b i f = ∑ e, nA θ a b i e * alQ θ e f + ∑ e, (θ.b2 e : ℝ) * (θ.Wq2 e f : ℝ) / 8 := by
  simp only [L2W.Q2, L2W.ell, vm, nA, alQ, sqrt64, ← sum_add_distrib, sum_div]
  exact sum_congr rfl fun e _ => by ring

theorem swap_mul {ι : Type*} (s : Finset ι) (F : ι → Fin 64 → ℝ) (α : Fin 64 → ℝ) :
    ∑ x ∈ s, ∑ e, F x e * α e = ∑ e, (∑ x ∈ s, F x e) * α e := by
  rw [sum_comm]; exact sum_congr rfl fun e _ => by rw [sum_mul]

theorem Dq_lin (a b : Fin 8) (i : Fin 63) (f : Fin 64) : Dq θ a b i f = ∑ e, nZ θ a b i e * alQ θ e f := by
  set β := ∑ e, (θ.b2 e : ℝ) * (θ.Wq2 e f : ℝ) / 8
  have h1 : ∀ b', ∑ a', ∑ i', θ.Q2 a' b' i' f = ∑ e, (∑ a', ∑ i', nA θ a' b' i' e) * alQ θ e f + 504 * β := by
    intro b'
    simp only [Q2_lin θ _ _ _ f, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← swap_mul, ← sum_congr rfl fun a' _ => (swap_mul univ (fun i' e => nA θ a' b' i' e) (fun e => alQ θ e f)).symm]
    push_cast; ring
  have h2 : ∀ i', ∑ a', ∑ b', θ.Q2 a' b' i' f = ∑ e, (∑ a', ∑ b', nA θ a' b' i' e) * alQ θ e f + 64 * β := by
    intro i'
    simp only [Q2_lin θ _ _ _ f, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← swap_mul, ← sum_congr rfl fun a' _ => (swap_mul univ (fun b' e => nA θ a' b' i' e) (fun e => alQ θ e f)).symm]
    push_cast; ring
  have h3 : ∑ a', ∑ b', ∑ i', θ.Q2 a' b' i' f = ∑ e, (∑ a', ∑ b', ∑ i', nA θ a' b' i' e) * alQ θ e f + 4032 * β := by
    have : ∑ a', ∑ b', ∑ i', θ.Q2 a' b' i' f = ∑ a', (∑ e, (∑ b', ∑ i', nA θ a' b' i' e) * alQ θ e f + 504 * β) := by
      refine sum_congr rfl fun a' _ => ?_
      simp only [Q2_lin θ _ _ _ f, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← swap_mul, ← sum_congr rfl fun b' _ => (swap_mul univ (fun i' e => nA θ a' b' i' e) (fun e => alQ θ e f)).symm]
      push_cast; ring
    rw [this, sum_add_distrib, swap_mul]; simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  simp only [Dq, L2W.qtok, L2W.qpos, h1, h2, h3, Q2_lin θ a b i f]
  simp only [nZ, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, div_mul_eq_mul_div, ← sum_div]
  rw [show β = (∑ x, (θ.b2 x : ℝ) * (θ.Wq2 x f : ℝ)) / 8 by simp only [β, sum_div]]
  push_cast; ring

theorem vEt_eq (a b : Fin 8) (i : Fin 63) (c : Fin 64) : vEt θ V a b i c = ∑ e, nZ θ a b i e * Mr θ V e c := by
  have hE : ∀ f, EtV θ V a b i f = ∑ e, nZ θ a b i e * (alQ θ e f - ∑ k, (∑ g, alQ θ e g * (V g k : ℝ)) * (V f k : ℝ)) := by
    intro f
    simp only [EtV, Dq_lin, mul_sub, sum_sub_distrib]
    rw [sub_right_inj]
    simp only [sum_mul, mul_sum]
    refine (sum_congr rfl fun k _ => sum_comm).trans ?_
    refine sum_comm.trans ?_
    exact sum_congr rfl fun e _ => sum_congr rfl fun k _ => sum_congr rfl fun g _ => by ring
  simp only [vEt, hE, Mr, mul_sum]
  refine sum_comm.trans ?_
  exact sum_congr rfl fun e _ => sum_congr rfl fun f _ => by ring

end FiveAxioms.FC.Tab
