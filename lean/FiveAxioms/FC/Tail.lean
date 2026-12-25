import FiveAxioms.FC.Glue

/-! # FC5 (f), part 3: final assembly of the FC-T5 soundness argument

Named forms of the quantities in `fc5_reduce`, and the bound that turns certified enclosures of them into a bound on every
centred logit gap between the network and M′₂. This is the symbolic content of the last two lines of `fiveax.fc.dsl.E_dsl`
(`rho2`, `G`). The remaining obligations are stated as hypotheses about attention-difference sums, so FC6 / FC7 discharge them
from certified tables:
* `hW`: `|∑_j Δa_j w_tj| ≤ U` (`up_`, `dn_` in dsl: LP / vertex bounds plus the `dev · werr` term, `attn_lin_upper`);
* `hL`: `|∑_j Δa_j g_j| ≤ Lab` (`Lab`);
* `hD`: `‖∑_j Δa_j cent V_j‖ ≤ nPD` (`nPD`, via `vec_sum_le`);
* `hm`: `|m_t| ≤ Mb`; `hsy`: `syl ≤ σ(hM2)`.

`Δa_j = attn2_ij − csm(sM2)_ij` (network minus mechanism). -/

open Finset

namespace FiveAxioms.FC

open FiveAxioms.X

variable {K T d r : ℕ}

/-- readout direction `r_t`. -/
noncomputable def rT (θ : L3W K T d) (t : Fin K) : Fin d → ℝ := fun e => (θ.gf e : ℝ) * ((θ.U e t : ℝ) - (∑ z, (θ.U e z : ℝ)) / K)
/-- exact layer-2 value of key `j`. -/
noncomputable def Vj (θ : L3W K T d) (c : Fin T → Fin K) (j : Fin T) : Fin d → ℝ := θ.val2 (θ.toL2W.ell (θ.toL2W.h1 c j))
/-- attention difference, network minus M′₂. -/
noncomputable def dA (θ : L3W K T d) (V : Fin d → Fin r → ℚ) (c : Fin T → Fin K) (i j : Fin T) : ℝ :=
  θ.attn2 c i j - csm (θ.sM2 V c) i j
noncomputable def mT (θ : L3W K T d) (V : Fin d → Fin r → ℚ) (c : Fin T → Fin K) (i : Fin T) (t : Fin K) : ℝ :=
  (∑ e, rT θ t e * cent (θ.hM2 V c i) e) / sig lnEps (θ.hM2 V c i)
noncomputable def gJ (θ : L3W K T d) (V : Fin d → Fin r → ℚ) (c : Fin T → Fin K) (i j : Fin T) : ℝ :=
  ∑ e, cent (θ.hM2 V c i) e * cent (Vj θ c j) e
noncomputable def wT (θ : L3W K T d) (V : Fin d → Fin r → ℚ) (c : Fin T → Fin K) (i : Fin T) (t : Fin K) (j : Fin T) : ℝ :=
  ∑ e, rT θ t e * cent (Vj θ c j) e - mT θ V c i t * gJ θ V c i j / (d * sig lnEps (θ.hM2 V c i))
noncomputable def rhoT (θ : L3W K T d) (V : Fin d → Fin r → ℚ) (c : Fin T → Fin K) (i : Fin T) : ℝ :=
  let x := θ.h2 c i
  let y := θ.hM2 V c i
  dotp (cent y) (fun e => cent x e - cent y e) * (sig lnEps x - sig lnEps y) / (d * sig lnEps y * (sig lnEps x + sig lnEps y)) -
    X.nrm (fun e => cent x e - cent y e) ^ 2 / (d * (sig lnEps x + sig lnEps y))

theorem fc5_reduce' (θ : L3W K T d) (V : Fin d → Fin r → ℚ) (hd : 0 < d) (c : Fin T → Fin K) (i : Fin T) (t : Fin K) :
    sig lnEps (θ.h2 c i) * cgap (θ.netLogits c i) (θ.mech2Logits V c i) t =
      ∑ j, dA θ V c i j * wT θ V c i t j + mT θ V c i t * rhoT θ V c i :=
  fc5_reduce θ V hd c i t

theorem cent_diff (θ : L3W K T d) (V : Fin d → Fin r → ℚ) (c : Fin T → Fin K) (i : Fin T) (e : Fin d) :
    cent (θ.h2 c i) e - cent (θ.hM2 V c i) e = ∑ j, dA θ V c i j * cent (Vj θ c j) e := by
  rw [h2_mix, hM2_mix, cent_mix_sub]; rfl

theorem L_eq (θ : L3W K T d) (V : Fin d → Fin r → ℚ) (c : Fin T → Fin K) (i : Fin T) :
    dotp (cent (θ.hM2 V c i)) (fun e => cent (θ.h2 c i) e - cent (θ.hM2 V c i) e) = ∑ j, dA θ V c i j * gJ θ V c i j := by
  simp only [dotp, cent_diff, gJ, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e _ => by ring

/-- `rho2` of dsl, with lower bounds `syl ≤ σy`, `sl ≤ σx` (dsl keeps the frozen factor 2 on the first term: sound, looser). -/
theorem rho_le (n σx σy L Q Lab ds nPD sl syl : ℝ) (hn : 0 < n) (hsl : 0 < sl) (hx : sl ≤ σx) (hsyl : 0 < syl) (hy : syl ≤ σy)
    (hL : |L| ≤ Lab) (hds : |σx - σy| ≤ ds) (hQ0 : 0 ≤ Q) (hQ : Q ≤ nPD ^ 2) :
    |L * (σx - σy) / (n * σy * (σx + σy)) - Q / (n * (σx + σy))| ≤
      2 * Lab * ds / (n * syl * (syl + sl)) + nPD ^ 2 / (n * (syl + sl)) := by
  have hσy : 0 < σy := lt_of_lt_of_le hsyl hy
  have hσx : 0 < σx := lt_of_lt_of_le hsl hx
  have hD1 : 0 < n * syl * (syl + sl) := by positivity
  have hD2 : 0 < n * (syl + sl) := by positivity
  have hLab : 0 ≤ Lab := le_trans (abs_nonneg _) hL
  have hds0 : 0 ≤ ds := le_trans (abs_nonneg _) hds
  have den1 : n * syl * (syl + sl) ≤ n * σy * (σx + σy) := by
    have : syl * (syl + sl) ≤ σy * (σx + σy) := mul_le_mul hy (by linarith) (by linarith) hσy.le
    nlinarith
  have den2 : n * (syl + sl) ≤ n * (σx + σy) := by nlinarith
  have t1 : |L * (σx - σy) / (n * σy * (σx + σy))| ≤ Lab * ds / (n * syl * (syl + sl)) := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < n * σy * (σx + σy))]
    calc |L| * |σx - σy| / (n * σy * (σx + σy)) ≤ Lab * ds / (n * σy * (σx + σy)) := by
          gcongr
      _ ≤ Lab * ds / (n * syl * (syl + sl)) := div_le_div_of_nonneg_left (by positivity) hD1 den1
  have t2 : |Q / (n * (σx + σy))| ≤ nPD ^ 2 / (n * (syl + sl)) := by
    rw [abs_of_nonneg (by positivity)]
    calc Q / (n * (σx + σy)) ≤ nPD ^ 2 / (n * (σx + σy)) := by gcongr
      _ ≤ nPD ^ 2 / (n * (syl + sl)) := div_le_div_of_nonneg_left (sq_nonneg _) hD2 den2
  have t1' : Lab * ds / (n * syl * (syl + sl)) ≤ 2 * Lab * ds / (n * syl * (syl + sl)) := by
    gcongr; nlinarith [mul_nonneg hLab hds0]
  calc _ ≤ |L * (σx - σy) / (n * σy * (σx + σy))| + |Q / (n * (σx + σy))| := abs_sub _ _
    _ ≤ _ := by linarith

theorem fc5_tail (sx G W m ρ U M P sl : ℝ) (hid : sx * G = W + m * ρ) (hW : |W| ≤ U) (hm : |m| ≤ M) (hρ : |ρ| ≤ P)
    (hsl : 0 < sl) (hx : sl ≤ sx) : |G| ≤ (U + M * P) / sl := by
  have hsx : 0 < sx := lt_of_lt_of_le hsl hx
  have hM : 0 ≤ M := le_trans (abs_nonneg _) hm
  have h1 : |sx * G| ≤ U + M * P := by
    rw [hid]; calc |W + m * ρ| ≤ |W| + |m| * |ρ| := by rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ U + M * P := by gcongr
  rw [abs_mul, abs_of_pos hsx] at h1
  rw [le_div_iff₀ hsl]
  calc |G| * sl ≤ |G| * sx := mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    _ = sx * |G| := by ring
    _ ≤ _ := h1

/-- **FC-T5 pointwise assembly.** Certified enclosures of the attention-difference sums, of `|m_t|` and of `σ(hM2)` bound the
centred logit gap between the network and M′₂ at `(c, i, t)`. -/
theorem fc5_point (θ : L3W K T d) (V : Fin d → Fin r → ℚ) (hd : 0 < d) (c : Fin T → Fin K) (i : Fin T) (t : Fin K)
    (U Lab nPD Mb syl : ℝ)
    (hW : |∑ j, dA θ V c i j * wT θ V c i t j| ≤ U)
    (hL : |∑ j, dA θ V c i j * gJ θ V c i j| ≤ Lab)
    (hD : X.nrm (fun e => ∑ j, dA θ V c i j * cent (Vj θ c j) e) ≤ nPD)
    (hm : |mT θ V c i t| ≤ Mb)
    (hsyl : 0 < syl) (hsy : syl ≤ sig lnEps (θ.hM2 V c i))
    (hsl : 0 < syl - nPD / Real.sqrt d) :
    |cgap (θ.netLogits c i) (θ.mech2Logits V c i) t| ≤
      (U + Mb * (2 * Lab * (nPD / Real.sqrt d) / (d * syl * (syl + (syl - nPD / Real.sqrt d))) +
        nPD ^ 2 / (d * (syl + (syl - nPD / Real.sqrt d))))) / (syl - nPD / Real.sqrt d) := by
  have he : (0 : ℝ) < lnEps := by norm_num [lnEps]
  set x := θ.h2 c i; set y := θ.hM2 V c i
  have hcd : (fun e => cent x e - cent y e) = fun e => ∑ j, dA θ V c i j * cent (Vj θ c j) e := funext (cent_diff θ V c i)
  have hds : |sig lnEps x - sig lnEps y| ≤ nPD / Real.sqrt d := by
    have := sig_sub_abs lnEps he hd x y
    rw [hcd] at this
    exact le_trans this (div_le_div_of_nonneg_right hD (Real.sqrt_nonneg _))
  have hsx : syl - nPD / Real.sqrt d ≤ sig lnEps x := by
    have := neg_abs_le (sig lnEps x - sig lnEps y); linarith
  have hρ := rho_le d (sig lnEps x) (sig lnEps y) (dotp (cent y) (fun e => cent x e - cent y e))
    (X.nrm (fun e => cent x e - cent y e) ^ 2) Lab (nPD / Real.sqrt d) nPD _ syl (Nat.cast_pos.2 hd) hsl hsx hsyl hsy
    (by rw [L_eq]; exact hL) hds (sq_nonneg _) (by rw [hcd]; exact pow_le_pow_left₀ (nrm_nonneg' _) hD 2)
  exact fc5_tail _ _ _ _ _ U Mb _ _ (fc5_reduce' θ V hd c i t) hW hm hρ hsl hsx

/-- `hW` from enclosures (`up_` of dsl): `w_j = w̃_j + e_j`, `a ≥ 0`, `∑ a w̃ ≤ Up`, `Lo ≤ ∑ a' w̃`, `|a − a'| ≤ dev`, `|e| ≤ werr`. -/
theorem attn_lin_upper {ι : Type*} (s : Finset ι) (a a' wt e dev werr : ι → ℝ) (Up Lo : ℝ)
    (hUp : ∑ j ∈ s, a j * wt j ≤ Up) (hLo : Lo ≤ ∑ j ∈ s, a' j * wt j)
    (hdev : ∀ j ∈ s, |a j - a' j| ≤ dev j) (he : ∀ j ∈ s, |e j| ≤ werr j) :
    ∑ j ∈ s, (a j - a' j) * (wt j + e j) ≤ Up - Lo + ∑ j ∈ s, dev j * werr j := by
  have split : ∑ j ∈ s, (a j - a' j) * (wt j + e j) =
      ∑ j ∈ s, a j * wt j - ∑ j ∈ s, a' j * wt j + ∑ j ∈ s, (a j - a' j) * e j := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  have herr : ∑ j ∈ s, (a j - a' j) * e j ≤ ∑ j ∈ s, dev j * werr j := by
    apply Finset.sum_le_sum; intro j hj
    calc (a j - a' j) * e j ≤ |(a j - a' j) * e j| := le_abs_self _
      _ = |a j - a' j| * |e j| := abs_mul _ _
      _ ≤ dev j * werr j := mul_le_mul (hdev j hj) (he j hj) (abs_nonneg _) (le_trans (abs_nonneg _) (hdev j hj))
  rw [split]; linarith

theorem nrm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Fin d → ℝ) :
    X.nrm (fun e => ∑ j ∈ s, f j e) ≤ ∑ j ∈ s, X.nrm (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [X.nrm]
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact le_trans (nrm_add_le' _ _) (by linarith)

/-- `nPD` of dsl: with `∑ Δ = 0`, `‖∑ Δ_j v_j‖ ≤ ∑ |Δ_j| ‖v_j − c‖` for any centre `c` (dsl: `c = ∑ am_j V_j`). -/
theorem vec_sum_le {ι : Type*} (s : Finset ι) (Δ : ι → ℝ) (v : ι → Fin d → ℝ) (c : Fin d → ℝ) (h0 : ∑ j ∈ s, Δ j = 0) :
    X.nrm (fun e => ∑ j ∈ s, Δ j * v j e) ≤ ∑ j ∈ s, |Δ j| * X.nrm (fun e => v j e - c e) := by
  have hc : (fun e => ∑ j ∈ s, Δ j * v j e) = fun e => ∑ j ∈ s, (fun e => (v j e - c e) * Δ j) e := by
    funext e
    have : ∑ j ∈ s, Δ j * c e = 0 := by rw [← Finset.sum_mul, h0, zero_mul]
    rw [← sub_zero (∑ j ∈ s, Δ j * v j e), ← this, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hc]
  refine le_trans (nrm_sum_le s _) (Finset.sum_le_sum fun j _ => ?_)
  rw [nrm_smul, mul_comm]

end FiveAxioms.FC
