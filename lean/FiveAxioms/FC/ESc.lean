import FiveAxioms.FC.EAlg
import FiveAxioms.FC.EFwd
import FiveAxioms.FC.GAlg

/-! # FC6: the layer-2 score gap between the network and M′₂ (`ctr`, `rho` of FC-DEF-E)

For query `i` with atom `(a, b) = (x_{i−1}, x_i)` and any key `j`:
`snet(i, j) − sM2(i, j) = C_i + ctr_j + tail_j`, where `C_i` does not depend on `j` (so it cancels in the softmax, `csm_add_row`),
`ctr_j = ∑_k (Δn · al_k) sA_k (be_k · n_j)` is the rank-16 part, and `|tail_j| ≤ (cA ‖Δn‖ + ‖vEt‖) ‖n_j‖`.
Here `Δn = ln0(h1_i) − ln0(R1(a, b, i))`, `n_j = ln0(h1_j)`, `cA` bounds the rank-16 tail of `A0` (Gram certificate A) and `vEt`
(`EAlg`) is the key-side image of the query tail `Q2 − qM2`. -/

open Finset Matrix

namespace FiveAxioms.FC.Ev

open FiveAxioms.X FiveAxioms.FC.Tab FiveAxioms.ProvedX FiveAxioms.FC

variable (θ : L3W 8 63 64) (V : Fin 64 → Fin 16 → ℚ)

/-- `Δn = ln0(h1_i) − ln0(R1(x_{i−1}, x_i, i))`. -/
noncomputable def dN (c : Fin 63 → Fin 8) (i : Fin 63) (e : Fin 64) : ℝ :=
  ln0 lnEps (θ.toL2W.h1 c i) e - ln0 lnEps (θ.toL2W.R1 (c (prv i)) (c i) i) e

noncomputable def nJ (c : Fin 63 → Fin 8) (j : Fin 63) : Fin 64 → ℝ := ln0 lnEps (θ.toL2W.h1 c j)

/-- rank-16 part of the score gap, with real frames `al`, `be` and factors `sA`. -/
noncomputable def ctrR (al be : Fin 64 → Fin 16 → ℚ) (sA : Fin 16 → ℚ) (c : Fin 63 → Fin 8) (i j : Fin 63) : ℝ :=
  ∑ k, (∑ e, dN θ c i e * (al e k : ℝ)) * (sA k : ℝ) * (∑ e, nJ θ c j e * (be e k : ℝ))

theorem sum_cent {n : ℕ} (x : Fin n → ℝ) (hn : 0 < n) : ∑ e, cent x e = 0 := by
  simp only [cent, X.mean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp; ring

theorem sum_ln0 {n : ℕ} (x : Fin n → ℝ) (hn : 0 < n) : ∑ e, ln0 lnEps x e = 0 := by
  simp only [ln0, ← Finset.sum_div, sum_cent x hn, zero_div]

theorem sum_dN (c : Fin 63 → Fin 8) (i : Fin 63) : ∑ e, dN θ c i e = 0 := by
  simp only [dN, Finset.sum_sub_distrib, sum_ln0 _ (by norm_num : 0 < 64), sub_zero]

theorem vm_add {n : ℕ} (u w : Fin n → ℝ) (M : Fin n → Fin n → ℚ) (f : Fin n) :
    vm (fun e => u e + w e) M f = vm u M f + vm w M f := by
  simp only [vm, add_mul, Finset.sum_add_distrib]

theorem ell_sub (x y : Fin 64 → ℝ) (f : Fin 64) :
    vm (θ.toL2W.ell x) θ.Wq2 f - vm (θ.toL2W.ell y) θ.Wq2 f =
      vm (fun e => (θ.g2 e : ℝ) * (ln0 lnEps x e - ln0 lnEps y e)) θ.Wq2 f := by
  simp only [vm, L2W.ell, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun e _ => by ring

theorem ell_split (x : Fin 64 → ℝ) (M : Fin 64 → Fin 64 → ℚ) (f : Fin 64) :
    vm (θ.toL2W.ell x) M f = vm (fun e => (θ.g2 e : ℝ) * ln0 lnEps x e) M f + vm (fun e => (θ.b2 e : ℝ)) M f := by
  rw [← vm_add]; rfl

theorem qM2_eq (a b : Fin 8) (i : Fin 63) (f : Fin 64) : θ.qM2 V a b i f = θ.toL2W.Q2 a b i f - EtV θ.toL2W V a b i f := by
  simp only [L3W.qM2, EtV, Dq]; ring

/-- centred vectors see only the doubly centred matrix. -/
theorem bilin_cent (u w : Fin 64 → ℝ) (hu : ∑ e, u e = 0) (hw : ∑ e, w e = 0) (M : Matrix (Fin 64) (Fin 64) ℝ) :
    ∑ e, ∑ e', u e * M e e' * w e' = ∑ e, ∑ e', u e * (Pm * M * Pm) e e' * w e' := by
  have hPw : Pm *ᵥ w = w := by
    funext e; simp only [mulVec, dotProduct, Pm, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum, hw, mul_zero, sub_zero]
  have huP : u ᵥ* Pm = u := by
    funext e; simp only [vecMul, dotProduct, Pm, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_mul, hu, zero_mul, sub_zero]
  have key : ∀ N : Matrix (Fin 64) (Fin 64) ℝ, ∑ e, ∑ e', u e * N e e' * w e' = u ⬝ᵥ (N *ᵥ w) := fun N => by
    simp only [dotProduct, mulVec, Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => by ring
  rw [key, key]
  have h3 : (Pm * M * Pm) *ᵥ w = Pm *ᵥ (M *ᵥ w) := by rw [← mulVec_mulVec, hPw, ← mulVec_mulVec]
  rw [h3, dotProduct_mulVec u Pm (M *ᵥ w), huP]

theorem A_entry (e e' : Fin 64) :
    (1 / 8 : ℝ) * ((θ.g2 e : ℝ) * (∑ f, (θ.Wq2 e f : ℝ) * (θ.Wk2 e' f : ℝ)) * (θ.g2 e' : ℝ)) =
      ((1 / 8 : ℝ) • (qD θ.g2 * qM θ.Wq2 * (qM θ.Wk2)ᵀ * qD θ.g2)) e e' := by
  simp only [qD]; rw [Matrix.smul_apply, Matrix.mul_diagonal, Matrix.mul_apply]
  simp only [Matrix.diagonal_mul, qM, Matrix.transpose_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun f _ => by ring

theorem TA_eq (u w : Fin 64 → ℝ) (hu : ∑ e, u e = 0) (hw : ∑ e, w e = 0) :
    ∑ f, vm (fun e => (θ.g2 e : ℝ) * u e) θ.Wq2 f / 8 * vm (fun e => (θ.g2 e : ℝ) * w e) θ.Wk2 f =
      ∑ e, ∑ e', u e * A0m θ.toL2W e e' * w e' := by
  have h1 : ∑ f, vm (fun e => (θ.g2 e : ℝ) * u e) θ.Wq2 f / 8 * vm (fun e => (θ.g2 e : ℝ) * w e) θ.Wk2 f =
      ∑ e, ∑ e', u e * ((1 / 8 : ℝ) • (qD θ.g2 * qM θ.Wq2 * (qM θ.Wk2)ᵀ * qD θ.g2)) e e' * w e' := by
    simp only [← A_entry]
    simp only [vm, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun e' _ => Finset.sum_congr rfl fun f _ => by ring
  have hA0 : A0m θ.toL2W = Pm * ((1 / 8 : ℝ) • (qD θ.g2 * qM θ.Wq2 * (qM θ.Wk2)ᵀ * qD θ.g2)) * Pm := by
    rw [A0m, Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
  rw [h1, bilin_cent u w hu hw, hA0]

/-- **score-gap identity.** -/
theorem score_gap (c : Fin 63 → Fin 8) (i : Fin 63) :
    ∃ C : ℝ, ∀ j : Fin 63, θ.toL2W.snet c i j - θ.sM2 V c i j =
      C + ∑ e, ∑ e', dN θ c i e * A0m θ.toL2W e e' * nJ θ c j e' + ∑ e, nJ θ c j e * vEt θ.toL2W V (c (prv i)) (c i) i e := by
  set a := c (prv i); set b := c i
  set u := dN θ c i
  refine ⟨∑ f, (vm (fun e => (θ.g2 e : ℝ) * u e) θ.Wq2 f / 8 + EtV θ.toL2W V a b i f) * vm (fun e => (θ.b2 e : ℝ)) θ.Wk2 f, ?_⟩
  intro j
  have hq : ∀ f, vm (θ.toL2W.ell (θ.toL2W.h1 c i)) θ.Wq2 f / Real.sqrt (64 : ℕ) - θ.qM2 V a b i f =
      vm (fun e => (θ.g2 e : ℝ) * u e) θ.Wq2 f / 8 + EtV θ.toL2W V a b i f := fun f => by
    rw [qM2_eq, sqrt64]; simp only [L2W.Q2, sqrt64]
    rw [show vm (θ.toL2W.ell (θ.toL2W.h1 c i)) θ.Wq2 f / 8 - (vm (θ.toL2W.ell (θ.toL2W.R1 a b i)) θ.Wq2 f / 8 -
        EtV θ.toL2W V a b i f) = (vm (θ.toL2W.ell (θ.toL2W.h1 c i)) θ.Wq2 f - vm (θ.toL2W.ell (θ.toL2W.R1 a b i)) θ.Wq2 f) / 8 +
        EtV θ.toL2W V a b i f by ring, ell_sub]
    rfl
  have hgap : θ.toL2W.snet c i j - θ.sM2 V c i j =
      ∑ f, (vm (fun e => (θ.g2 e : ℝ) * u e) θ.Wq2 f / 8 + EtV θ.toL2W V a b i f) * vm (θ.toL2W.ell (θ.toL2W.h1 c j)) θ.Wk2 f := by
    simp only [L2W.snet, L2W.bil, L3W.sM2, Finset.sum_div, ← Finset.sum_sub_distrib, ← hq]
    exact Finset.sum_congr rfl fun f _ => by ring
  rw [hgap]
  simp only [ell_split θ _ θ.Wk2, mul_add, Finset.sum_add_distrib, add_mul]
  have hA := TA_eq θ u (nJ θ c j) (sum_dN θ c i) (sum_ln0 _ (by norm_num))
  have hC : ∑ f, EtV θ.toL2W V a b i f * vm (fun e => (θ.g2 e : ℝ) * ln0 lnEps (θ.toL2W.h1 c j) e) θ.Wk2 f =
      ∑ e, nJ θ c j e * vEt θ.toL2W V a b i e := by
    simp only [vm, vEt, nJ, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
  simp only [nJ] at hA hC
  rw [hA, hC]; simp only [nJ]; ring

theorem abs_dotp_le {n : ℕ} (u v : Fin n → ℝ) : |∑ e, u e * v e| ≤ X.nrm u * X.nrm v := by
  rw [abs_le]; constructor
  · have := dotp_le (fun e => -u e) v
    have hn : X.nrm (fun e => -u e) = X.nrm u := by simp [X.nrm]
    simp only [dotp, neg_mul, Finset.sum_neg_distrib, hn] at this; linarith
  · exact dotp_le u v

/-- **score-gap bound.** With the Gram bound `cA` on the rank-16 tail of `A0`, the score gap is `C_i + ctr_j` up to
`(cA ‖Δn‖ + ‖vEt‖) ‖n_j‖`. -/
theorem score_gap_bound (al be : Fin 64 → Fin 16 → ℚ) (sA : Fin 16 → ℚ) (cA : ℝ)
    (hgram : ∀ w : Fin 64 → ℝ, X.nrm (fun e => ∑ e', (A0m θ.toL2W e e' - ∑ r, (al e r : ℝ) * (sA r : ℝ) * (be e' r : ℝ)) * w e') ≤
      cA * X.nrm w)
    (c : Fin 63 → Fin 8) (i : Fin 63) :
    ∃ C : ℝ, ∀ j : Fin 63, |θ.toL2W.snet c i j - θ.sM2 V c i j - C - ctrR θ al be sA c i j| ≤
      (cA * X.nrm (dN θ c i) + X.nrm (vEt θ.toL2W V (c (prv i)) (c i) i)) * X.nrm (nJ θ c j) := by
  obtain ⟨C, hC⟩ := score_gap θ V c i
  refine ⟨C, fun j => ?_⟩
  rw [hC j, bilin_split (dN θ c i) (nJ θ c j) (A0m θ.toL2W) (fun e r => (al e r : ℝ)) (fun e r => (be e r : ℝ)) (fun r => (sA r : ℝ))]
  have ht := bilin_tail_le (dN θ c i) (nJ θ c j) (fun e e' => A0m θ.toL2W e e' - ∑ r, (al e r : ℝ) * (sA r : ℝ) * (be e' r : ℝ)) cA
    (hgram _)
  have hv := abs_dotp_le (nJ θ c j) (vEt θ.toL2W V (c (prv i)) (c i) i)
  have e1 : ctrR θ al be sA c i j = ∑ r, (∑ e, dN θ c i e * (al e r : ℝ)) * (sA r : ℝ) * (∑ e, nJ θ c j e * (be e r : ℝ)) := rfl
  rw [e1]
  calc _ = |(∑ e, ∑ e', dN θ c i e * (A0m θ.toL2W e e' - ∑ r, (al e r : ℝ) * (sA r : ℝ) * (be e' r : ℝ)) * nJ θ c j e') +
        ∑ e, nJ θ c j e * vEt θ.toL2W V (c (prv i)) (c i) i e| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ cA * X.nrm (dN θ c i) * X.nrm (nJ θ c j) + X.nrm (nJ θ c j) * X.nrm (vEt θ.toL2W V (c (prv i)) (c i) i) := add_le_add ht hv
    _ = _ := by ring

end FiveAxioms.FC.Ev

/-! # FC6: the LN2 input gap `‖Δn‖` (`nPl`, `nu` of FC-DEF-E)

`cent(h1_i) − cent(R1(x_{i−1}, x_i, i)) = ∑_k off_k (cent v1_k − cent v1_{i−1})`, with `off` the layer-1 attention row with the
previous-token entry set to 0 (that term vanishes). Two bounds on its norm, both used by dsl (`nPl` is their minimum):
* centre bound: `∑ off_k ‖cent v1_k − C‖ + msum ‖cent v1_{i−1} − C‖` for any centre `C` (the stored `c1`, table `nv1`);
* frame bound: `√o₁ ‖lc‖ + 2·msum·√64·c117`, with `lc = ∑ off_k ψ_k − msum ψ_{i−1}` (table `psi1`), from `M1 = UQ Q1ᵀ + X1`.
Then `‖Δn‖ ≤ ‖cent h1 − cent R1‖/σ(h1) + ‖cent R1‖·|1/σ(h1) − 1/σ(R1)|` (`ln0_diff_nrm`), and `‖Δn‖ ≤ 16`. -/

open Finset Matrix

namespace FiveAxioms.FC.Ev

open FiveAxioms.X FiveAxioms.FC.Tab FiveAxioms.ProvedX FiveAxioms.FC

theorem csm_sum {T : ℕ} (s : Fin T → Fin T → ℝ) (i : Fin T) : ∑ j, csm s i j = 1 := by
  simp only [csm]; rw [← Finset.sum_filter, ← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨i, by simp⟩).ne'

theorem csm_nonneg {T : ℕ} (s : Fin T → Fin T → ℝ) (i j : Fin T) : 0 ≤ csm s i j := by
  simp only [csm]; split_ifs
  · exact div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  · exact le_refl 0

theorem l1attn_csm (θ : L1W 8 63 64) (c : Fin 63 → Fin 8) : θ.attn c = csm (fun i j => θ.score (c i) i (c j) j) := rfl

theorem ln0_nrm_le {n : ℕ} (x : Fin n → ℝ) (hn : 0 < n) : X.nrm (ln0 lnEps x) ≤ Real.sqrt n := by
  have he : (0 : ℝ) < lnEps := by norm_num [lnEps]
  have hs : 0 < sig lnEps x := Real.sqrt_pos.2 (by have := sq_nonneg (X.nrm (cent x)); positivity)
  have e1 : X.nrm (ln0 lnEps x) = X.nrm (cent x) / sig lnEps x := by
    have : ln0 lnEps x = fun e => cent x e * (1 / sig lnEps x) := funext fun e => by simp only [ln0]; ring
    rw [this, nrm_smul, abs_of_pos (by positivity)]; ring
  rw [e1, div_le_iff₀ hs]
  have h2 := sig_ge lnEps he.le hn x
  rw [div_le_iff₀ (Real.sqrt_pos.2 (by exact_mod_cast hn))] at h2
  linarith [mul_comm (sig lnEps x) (Real.sqrt n)]

/-- operator-norm bound of the transpose (`‖Aᵀ w‖ ≤ c ‖w‖` from `‖A v‖ ≤ c ‖v‖`). -/
theorem nrm_transpose_le {m n : ℕ} (A : Fin m → Fin n → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ v : Fin n → ℝ, X.nrm (fun i => ∑ j, A i j * v j) ≤ c * X.nrm v) (w : Fin m → ℝ) :
    X.nrm (fun j => ∑ i, A i j * w i) ≤ c * X.nrm w := by
  set z : Fin n → ℝ := fun j => ∑ i, A i j * w i
  have hz : X.nrm z ^ 2 = ∑ i, w i * ∑ j, A i j * z j := by
    rw [nrm_sq_eq]
    calc ∑ j, z j ^ 2 = ∑ j, (∑ i, A i j * w i) * z j := Finset.sum_congr rfl fun j _ => by rw [sq]
      _ = ∑ j, ∑ i, A i j * w i * z j := by simp only [Finset.sum_mul]
      _ = ∑ i, ∑ j, A i j * w i * z j := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have h1 : X.nrm z ^ 2 ≤ X.nrm w * (c * X.nrm z) := by
    rw [hz]; exact le_trans (dotp_le w _) (mul_le_mul_of_nonneg_left (h z) (nrm_nonneg' _))
  rcases eq_or_lt_of_le (nrm_nonneg' z) with h0 | h0
  · rw [← h0]; exact mul_nonneg hc (nrm_nonneg' _)
  · have : X.nrm z * X.nrm z ≤ X.nrm z * (c * X.nrm w) := by nlinarith
    exact le_of_mul_le_mul_left this h0

variable (θ : L3W 8 63 64)

/-- layer-1 attention row with the previous-token entry removed. -/
noncomputable def off (c : Fin 63 → Fin 8) (i k : Fin 63) : ℝ := if k = prv i then 0 else θ.toL1W.attn c i k

theorem off_nonneg (c : Fin 63 → Fin 8) (i k : Fin 63) : 0 ≤ off θ c i k := by
  simp only [off]; split_ifs
  · exact le_refl 0
  · rw [l1attn_csm]; exact csm_nonneg _ _ _

theorem cent_add {n : ℕ} (x y : Fin n → ℝ) (e : Fin n) : cent (fun f => x f + y f) e = cent x e + cent y e := by
  simp only [cent, X.mean, Finset.sum_add_distrib]; ring

theorem cent_sum {n T : ℕ} (a : Fin T → ℝ) (v : Fin T → Fin n → ℝ) (e : Fin n) :
    cent (fun f => ∑ k, a k * v k f) e = ∑ k, a k * cent (v k) e := by
  simp only [cent, X.mean, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]; simp only [mul_div_assoc]

/-- the layer-1 difference identity. -/
theorem cent_h1_R1 (c : Fin 63 → Fin 8) (i : Fin 63) (e : Fin 64) :
    cent (θ.toL2W.h1 c i) e - cent (θ.toL2W.R1 (c (prv i)) (c i) i) e =
      ∑ k, off θ c i k * (cent (θ.toL2W.v1 (c k) k) e - cent (θ.toL2W.v1 (c (prv i)) (prv i)) e) := by
  have hs : ∑ k, θ.toL1W.attn c i k = 1 := by rw [l1attn_csm]; exact csm_sum _ _
  have h1 : cent (θ.toL2W.h1 c i) e = cent (θ.toL2W.e0 (c i) i) e + ∑ k, θ.toL1W.attn c i k * cent (θ.toL2W.v1 (c k) k) e := by
    rw [show θ.toL2W.h1 c i = fun f => θ.toL2W.e0 (c i) i f + ∑ k, θ.toL1W.attn c i k * θ.toL2W.v1 (c k) k f from rfl, cent_add,
      cent_sum]
  have h2 : cent (θ.toL2W.R1 (c (prv i)) (c i) i) e = cent (θ.toL2W.e0 (c i) i) e + cent (θ.toL2W.v1 (c (prv i)) (prv i)) e := by
    rw [show θ.toL2W.R1 (c (prv i)) (c i) i = fun f => θ.toL2W.e0 (c i) i f + θ.toL2W.v1 (c (prv i)) (prv i) f from rfl, cent_add]
  have h4 : ∀ k, θ.toL1W.attn c i k * (cent (θ.toL2W.v1 (c k) k) e - cent (θ.toL2W.v1 (c (prv i)) (prv i)) e) =
      off θ c i k * (cent (θ.toL2W.v1 (c k) k) e - cent (θ.toL2W.v1 (c (prv i)) (prv i)) e) := fun k => by
    simp only [off]; split_ifs with hk
    · rw [hk, sub_self, mul_zero, mul_zero]
    · rfl
  rw [h1, h2, ← Finset.sum_congr rfl (fun k _ => h4 k)]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]; ring

/-- centre bound on `‖cent h1 − cent R1‖`. -/
theorem gap_centre (c : Fin 63 → Fin 8) (i : Fin 63) (C : Fin 64 → ℝ) :
    X.nrm (fun e => cent (θ.toL2W.h1 c i) e - cent (θ.toL2W.R1 (c (prv i)) (c i) i) e) ≤
      ∑ k, off θ c i k * X.nrm (fun e => cent (θ.toL2W.v1 (c k) k) e - C e) +
        (∑ k, off θ c i k) * X.nrm (fun e => cent (θ.toL2W.v1 (c (prv i)) (prv i)) e - C e) := by
  set x : Fin 63 → Fin 64 → ℝ := fun k e => cent (θ.toL2W.v1 (c k) k) e - C e
  set y : Fin 64 → ℝ := fun e => cent (θ.toL2W.v1 (c (prv i)) (prv i)) e - C e
  have hid : (fun e => cent (θ.toL2W.h1 c i) e - cent (θ.toL2W.R1 (c (prv i)) (c i) i) e) =
      fun e => (fun e => ∑ k, (fun e => x k e * off θ c i k) e) e + (fun e => y e * (-(∑ k, off θ c i k))) e := by
    funext e; rw [cent_h1_R1]
    have hk : ∀ k, off θ c i k * (cent (θ.toL2W.v1 (c k) k) e - cent (θ.toL2W.v1 (c (prv i)) (prv i)) e) =
        x k e * off θ c i k + -(off θ c i k * y e) := fun k => by simp only [x, y]; ring
    rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul]; ring
  rw [hid]
  refine le_trans (nrm_add_le' _ _) (add_le_add (le_trans (nrm_sum_le _ _) (Finset.sum_le_sum fun k _ => ?_)) ?_)
  · rw [nrm_smul, abs_of_nonneg (off_nonneg θ c i k), mul_comm]
  · rw [nrm_smul, abs_neg, abs_of_nonneg (Finset.sum_nonneg fun k _ => off_nonneg θ c i k), mul_comm]

theorem sig_pos {n : ℕ} (x : Fin n → ℝ) : 0 < sig lnEps x :=
  Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (by norm_num [lnEps]))

/-- `‖Δn‖` from any bound `G` on `‖cent h1 − cent R1‖`. -/
theorem dN_le (c : Fin 63 → Fin 8) (i : Fin 63) (G : ℝ)
    (hG : X.nrm (fun e => cent (θ.toL2W.h1 c i) e - cent (θ.toL2W.R1 (c (prv i)) (c i) i) e) ≤ G) :
    X.nrm (dN θ c i) ≤ min (G / sig lnEps (θ.toL2W.h1 c i) + X.nrm (cent (θ.toL2W.R1 (c (prv i)) (c i) i)) *
      |1 / sig lnEps (θ.toL2W.h1 c i) - 1 / sig lnEps (θ.toL2W.R1 (c (prv i)) (c i) i)|) 16 := by
  refine le_min ?_ ?_
  · refine le_trans (ln0_diff_nrm lnEps _ _ (sig_pos _) (sig_pos _)) ?_
    gcongr
    exact (sig_pos _).le
  · have h1 := ln0_nrm_le (θ.toL2W.h1 c i) (by norm_num)
    have h2 := ln0_nrm_le (θ.toL2W.R1 (c (prv i)) (c i) i) (by norm_num)
    have e8 : Real.sqrt ((64 : ℕ) : ℝ) = 8 := sqrt64
    have hneg : X.nrm (fun e => -ln0 lnEps (θ.toL2W.R1 (c (prv i)) (c i) i) e) = X.nrm (ln0 lnEps (θ.toL2W.R1 (c (prv i)) (c i) i)) := by
      simp [X.nrm]
    have := nrm_add_le' (ln0 lnEps (θ.toL2W.h1 c i)) (fun e => -ln0 lnEps (θ.toL2W.R1 (c (prv i)) (c i) i) e)
    rw [hneg] at this
    have e : dN θ c i = fun e => ln0 lnEps (θ.toL2W.h1 c i) e + -ln0 lnEps (θ.toL2W.R1 (c (prv i)) (c i) i) e := by
      funext e; simp only [dN]; ring
    rw [e]; linarith

theorem vm_vecMul (u : Fin 64 → ℝ) (A : Fin 64 → Fin 64 → ℚ) : vm u A = u ᵥ* qM A := by
  funext b; simp only [vm, vecMul, dotProduct, qM]

theorem cent_vecMul (y : Fin 64 → ℝ) : cent y = y ᵥ* Pm := by
  funext e; simp only [cent, X.mean, vecMul, dotProduct, Pm, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_mul]; ring

/-- `cent v1(t, k) = ln0(e0(t, k)) M1 + const` (row action of `M1 = diag(g1) Wv Wo P`). -/
theorem cent_v1 (t : Fin 8) (k : Fin 63) :
    cent (θ.toL2W.v1 t k) = ln0 lnEps (θ.toL2W.e0 t k) ᵥ* M1m θ.toL2W +
      (fun f => (θ.toL1W.b f : ℝ)) ᵥ* (qM θ.Wv * qM θ.Wo * Pm) := by
  have hu : θ.toL1W.u t k = fun e => (θ.toL1W.g e : ℝ) * ln0 lnEps (θ.toL2W.e0 t k) e + (θ.toL1W.b e : ℝ) := rfl
  rw [cent_vecMul, L2W.v1, vm_vecMul, vm_vecMul, vecMul_vecMul, vecMul_vecMul, hu]
  rw [show (fun e => (θ.toL1W.g e : ℝ) * ln0 lnEps (θ.toL2W.e0 t k) e + (θ.toL1W.b e : ℝ)) =
      ln0 lnEps (θ.toL2W.e0 t k) ᵥ* qD θ.toL1W.g + (fun e => (θ.toL1W.b e : ℝ)) by
    funext e; simp only [qD, vecMul_diagonal, Pi.add_apply]; ring]
  rw [add_vecMul, vecMul_vecMul]
  simp only [M1m, Matrix.mul_assoc]

/-- frame bound on `‖cent h1 − cent R1‖` with `M1 = UQ Q1ᵀ + X1` (matrices `UQm`, `Q1m`). -/
theorem gap_frame (UQm Q1m : Matrix (Fin 64) (Fin 16) ℝ) (sqo c117 : ℝ) (hc : 0 ≤ c117)
    (hQ : ∀ w : Fin 16 → ℝ, X.nrm (Q1m *ᵥ w) ≤ sqo * X.nrm w)
    (hX : ∀ v : Fin 64 → ℝ, X.nrm ((M1m θ.toL2W - UQm * Q1mᵀ) *ᵥ v) ≤ c117 * X.nrm v)
    (c : Fin 63 → Fin 8) (i : Fin 63) :
    X.nrm (fun e => cent (θ.toL2W.h1 c i) e - cent (θ.toL2W.R1 (c (prv i)) (c i) i) e) ≤
      sqo * X.nrm ((fun f => ∑ k, off θ c i k * ln0 lnEps (θ.toL2W.e0 (c k) k) f -
          (∑ k, off θ c i k) * ln0 lnEps (θ.toL2W.e0 (c (prv i)) (prv i)) f) ᵥ* UQm) +
        c117 * (2 * (∑ k, off θ c i k) * 8) := by
  set ms := ∑ k, off θ c i k
  set L : Fin 63 → Fin 64 → ℝ := fun k => ln0 lnEps (θ.toL2W.e0 (c k) k)
  set x : Fin 64 → ℝ := fun f => ∑ k, off θ c i k * L k f - ms * L (prv i) f
  have hsum : ∀ (M : Matrix (Fin 64) (Fin 64) ℝ) (e : Fin 64), ∑ k, off θ c i k * ((L k ᵥ* M) e - (L (prv i) ᵥ* M) e) = (x ᵥ* M) e := by
    intro M e; simp only [x, vecMul, dotProduct, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, mul_sub]
    rw [Finset.sum_comm]
    refine congrArg₂ HSub.hSub ?_ ?_
    · exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun k _ => by ring
    · simp only [ms, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun k _ => by ring
  set X1 := M1m θ.toL2W - UQm * Q1mᵀ
  have hid : (fun e => cent (θ.toL2W.h1 c i) e - cent (θ.toL2W.R1 (c (prv i)) (c i) i) e) =
      fun e => (Q1m *ᵥ (x ᵥ* UQm)) e + (X1ᵀ *ᵥ x) e := by
    funext e; rw [cent_h1_R1]; simp only [cent_v1, Pi.add_apply, add_sub_add_right_eq_sub]
    rw [hsum, mulVec_transpose, ← vecMul_transpose, vecMul_vecMul, ← Pi.add_apply (x ᵥ* (UQm * Q1mᵀ)), ← vecMul_add]
    simp only [X1, add_sub_cancel]
  rw [hid]
  have hx : X.nrm x ≤ 2 * ms * 8 := by
    have h8 : ∀ k, X.nrm (L k) ≤ 8 := fun k => by have := ln0_nrm_le (θ.toL2W.e0 (c k) k) (by norm_num); rwa [sqrt64] at this
    have hms : 0 ≤ ms := Finset.sum_nonneg fun k _ => off_nonneg θ c i k
    have e : x = fun f => (fun f => ∑ k, (fun f => L k f * off θ c i k) f) f + (fun f => L (prv i) f * (-ms)) f := by
      funext f; simp only [x]; rw [Finset.sum_congr rfl fun k _ => mul_comm (off θ c i k) (L k f)]; ring
    rw [e]
    refine le_trans (nrm_add_le' _ _) ?_
    have t1 : X.nrm (fun f => ∑ k, L k f * off θ c i k) ≤ 8 * ms := by
      refine le_trans (nrm_sum_le _ _) ?_
      calc ∑ k, X.nrm (fun f => L k f * off θ c i k) = ∑ k, X.nrm (L k) * off θ c i k := Finset.sum_congr rfl fun k _ => by
            rw [nrm_smul, abs_of_nonneg (off_nonneg θ c i k)]
        _ ≤ ∑ k, 8 * off θ c i k := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (h8 k) (off_nonneg θ c i k)
        _ = 8 * ms := by rw [← Finset.mul_sum]
    have t2 : X.nrm (fun f => L (prv i) f * -ms) ≤ 8 * ms := by
      rw [nrm_smul, abs_neg, abs_of_nonneg hms]; exact mul_le_mul_of_nonneg_right (h8 _) hms
    linarith
  have hXt := nrm_transpose_le (fun a b => X1 a b) c117 hc (fun v => hX v) x
  refine le_trans (nrm_add_le' _ _) (add_le_add (hQ _) (le_trans hXt (mul_le_mul_of_nonneg_left hx hc)))

end FiveAxioms.FC.Ev

/-! # FC6: value side of FC-DEF-E (`phi`, `nvd`, `gj`, `gerr`, `vh`, `Y`)

`cent V_j = n_j MV + c_V` (row action, `MV = diag(g2) Wv2 Wo2 P`, `n_j = ln0(h1_j)`), and with `MV = PV QVᵀ + XV`:
`cent V_j = QV φ_j + XVᵀ n_j + c_V`, `φ_j = n_j PV`. Consequences:
* `‖cent V_j − (QV φ̄ + c_V)‖ ≤ √o_V ‖φ_j − φ̄‖ + 8 cV` for any `φ̄` (`nvd`);
* `gJ_j = Y · (φ_j − φ̄) + e_j + K` with `Y = cent(y) QV`, `|e_j| ≤ 8 cV ‖cent y‖`, `K` independent of `j` (`gj`, `gerr`);
* for any vector `ρ`: `ρ · cent V_j = n_j · (g2 ⊙ Wv2Wo2 Pρ) + b2 · Wv2Wo2 Pρ` (frames `Fq`, `Fr`; constants `cq`, `cr`). -/

open Finset Matrix

namespace FiveAxioms.FC.Ev

open FiveAxioms.X FiveAxioms.FC.Tab FiveAxioms.ProvedX FiveAxioms.FC

variable (θ : L3W 8 63 64)

/-- `c_V = b2 Wv2 Wo2 P`. -/
noncomputable def cvb : Fin 64 → ℝ := (fun f => (θ.b2 f : ℝ)) ᵥ* (qM θ.Wv2 * qM θ.Wo2 * Pm)

theorem ell_vec (x : Fin 64 → ℝ) : θ.toL2W.ell x = ln0 lnEps x ᵥ* qD θ.g2 + fun e => (θ.b2 e : ℝ) := by
  funext e; simp only [L2W.ell, qD, vecMul_diagonal, Pi.add_apply]; ring

theorem cent_Vj (c : Fin 63 → Fin 8) (j : Fin 63) : cent (Vj θ c j) = nJ θ c j ᵥ* MVm θ + cvb θ := by
  rw [cent_vecMul, Vj, L3W.val2, vm_vecMul, vm_vecMul, vecMul_vecMul, vecMul_vecMul, ell_vec, add_vecMul, vecMul_vecMul]
  simp only [MVm, cvb, nJ, Matrix.mul_assoc]

theorem cent_Vj_frame (PVm QVm : Matrix (Fin 64) (Fin 16) ℝ) (c : Fin 63 → Fin 8) (j : Fin 63) :
    cent (Vj θ c j) = QVm *ᵥ (nJ θ c j ᵥ* PVm) + (MVm θ - PVm * QVmᵀ)ᵀ *ᵥ nJ θ c j + cvb θ := by
  rw [cent_Vj, mulVec_transpose, ← vecMul_transpose, vecMul_vecMul, ← vecMul_add, add_sub_cancel]

theorem nJ_nrm (c : Fin 63 → Fin 8) (j : Fin 63) : X.nrm (nJ θ c j) ≤ 8 := by
  have := ln0_nrm_le (θ.toL2W.h1 c j) (by norm_num); rwa [sqrt64] at this

theorem nrm_add3_sub (a b c d : Fin 64 → ℝ) : (fun e => (a + b + c) e - (d + c) e) = fun e => (a - d) e + b e := by
  funext e; simp only [Pi.add_apply, Pi.sub_apply]; ring

/-- `nvd`: centre bound for the values. -/
theorem nvd_le (PVm QVm : Matrix (Fin 64) (Fin 16) ℝ) (sqo cV : ℝ) (hcV : 0 ≤ cV)
    (hQ : ∀ w : Fin 16 → ℝ, X.nrm (QVm *ᵥ w) ≤ sqo * X.nrm w)
    (hX : ∀ v : Fin 64 → ℝ, X.nrm ((MVm θ - PVm * QVmᵀ) *ᵥ v) ≤ cV * X.nrm v)
    (c : Fin 63 → Fin 8) (j : Fin 63) (φb : Fin 16 → ℝ) :
    X.nrm (fun e => cent (Vj θ c j) e - (QVm *ᵥ φb + cvb θ) e) ≤
      sqo * X.nrm (fun r => (nJ θ c j ᵥ* PVm) r - φb r) + cV * 8 := by
  rw [cent_Vj_frame θ PVm QVm, nrm_add3_sub]
  have h1 : (fun e => (QVm *ᵥ (nJ θ c j ᵥ* PVm) - QVm *ᵥ φb) e) = QVm *ᵥ (fun r => (nJ θ c j ᵥ* PVm) r - φb r) := by
    funext e; simp only [mulVec, dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [show (fun e => (QVm *ᵥ (nJ θ c j ᵥ* PVm) - QVm *ᵥ φb) e + ((MVm θ - PVm * QVmᵀ)ᵀ *ᵥ nJ θ c j) e) =
      fun e => (QVm *ᵥ (fun r => (nJ θ c j ᵥ* PVm) r - φb r)) e + ((MVm θ - PVm * QVmᵀ)ᵀ *ᵥ nJ θ c j) e by rw [← h1]]
  have hXt := nrm_transpose_le (fun a b => (MVm θ - PVm * QVmᵀ) a b) cV hcV (fun v => hX v) (nJ θ c j)
  exact le_trans (nrm_add_le' _ _) (add_le_add (hQ _) (le_trans hXt (mul_le_mul_of_nonneg_left (nJ_nrm θ c j) hcV)))

/-- `gj` / `gerr`: decomposition of `gJ_j`. -/
theorem gJ_split (V : Fin 64 → Fin 16 → ℚ) (PVm QVm : Matrix (Fin 64) (Fin 16) ℝ) (c : Fin 63 → Fin 8) (i : Fin 63)
    (φb : Fin 16 → ℝ) : ∃ K : ℝ, ∀ j, gJ θ V c i j =
      (cent (θ.hM2 V c i) ᵥ* QVm) ⬝ᵥ (fun r => (nJ θ c j ᵥ* PVm) r - φb r) +
        cent (θ.hM2 V c i) ⬝ᵥ ((MVm θ - PVm * QVmᵀ)ᵀ *ᵥ nJ θ c j) + K := by
  refine ⟨(cent (θ.hM2 V c i) ᵥ* QVm) ⬝ᵥ φb + cent (θ.hM2 V c i) ⬝ᵥ cvb θ, fun j => ?_⟩
  have e1 : gJ θ V c i j = cent (θ.hM2 V c i) ⬝ᵥ cent (Vj θ c j) := rfl
  rw [e1, cent_Vj_frame θ PVm QVm, dotProduct_add, dotProduct_add, dotProduct_mulVec]
  have : (cent (θ.hM2 V c i) ᵥ* QVm) ⬝ᵥ (fun r => (nJ θ c j ᵥ* PVm) r - φb r) =
      (cent (θ.hM2 V c i) ᵥ* QVm) ⬝ᵥ (nJ θ c j ᵥ* PVm) - (cent (θ.hM2 V c i) ᵥ* QVm) ⬝ᵥ φb := by
    rw [← dotProduct_sub]; rfl
  rw [this]; ring

theorem gerr_le (V : Fin 64 → Fin 16 → ℚ) (PVm QVm : Matrix (Fin 64) (Fin 16) ℝ) (cV : ℝ) (hcV : 0 ≤ cV)
    (hX : ∀ v : Fin 64 → ℝ, X.nrm ((MVm θ - PVm * QVmᵀ) *ᵥ v) ≤ cV * X.nrm v) (c : Fin 63 → Fin 8) (i j : Fin 63) :
    |cent (θ.hM2 V c i) ⬝ᵥ ((MVm θ - PVm * QVmᵀ)ᵀ *ᵥ nJ θ c j)| ≤ X.nrm (cent (θ.hM2 V c i)) * (cV * 8) := by
  have hXt := nrm_transpose_le (fun a b => (MVm θ - PVm * QVmᵀ) a b) cV hcV (fun v => hX v) (nJ θ c j)
  refine le_trans (abs_dotp_le _ _) (mul_le_mul_of_nonneg_left (le_trans hXt ?_) (nrm_nonneg' _))
  exact mul_le_mul_of_nonneg_left (nJ_nrm θ c j) hcV

/-- the projection frame of a direction `ρ` through the values. -/
noncomputable def frv (ρ : Fin 64 → ℝ) : Fin 64 → ℝ := fun e => (θ.g2 e : ℝ) * ((qM θ.Wv2 * qM θ.Wo2) *ᵥ cent ρ) e
noncomputable def crv (ρ : Fin 64 → ℝ) : ℝ := (fun e => (θ.b2 e : ℝ)) ⬝ᵥ ((qM θ.Wv2 * qM θ.Wo2) *ᵥ cent ρ)

theorem Pm_mulVec (ρ : Fin 64 → ℝ) : Pm *ᵥ ρ = cent ρ := by
  funext e; simp only [cent, X.mean, mulVec, dotProduct, Pm, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum]; ring

theorem dir_Vj (ρ : Fin 64 → ℝ) (c : Fin 63 → Fin 8) (j : Fin 63) :
    ρ ⬝ᵥ cent (Vj θ c j) = nJ θ c j ⬝ᵥ frv θ ρ + crv θ ρ := by
  rw [cent_vecMul, Vj, L3W.val2, vm_vecMul, vm_vecMul, vecMul_vecMul, vecMul_vecMul, dotProduct_comm, ← dotProduct_mulVec,
    ← Matrix.mul_assoc, ← mulVec_mulVec, Pm_mulVec, ell_vec, add_dotProduct, ← dotProduct_mulVec]
  simp only [frv, crv, nJ, dotProduct, qD, mulVec_diagonal]

end FiveAxioms.FC.Ev
