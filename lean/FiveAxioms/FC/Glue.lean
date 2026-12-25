import FiveAxioms.FC.Core

/-! # FC5 (f), part 2: reduction of the FC-T5 gap to the core identity

* `cgap_readout`: the centred logit gap of two final-LN readouts is `∑_e r_te (ln0 x − ln0 y)_e`, with
  `r_te = g_f,e (U_et − mean_z U_ez)`. The final-LN bias cancels.
* `fc5_reduce`: for M′₂ the network residual `h2` and the mechanism residual `hM2` are `mix` over the same `h1_i` and
  the same exact layer-2 values. So `σ(h2) · cgap = ∑_j (attn2 − csm sM2)_ij w_tj + m_t ρ`, the exact form that
  FC-DEF-E bounds. Any bound on the right side divided by `σ(h2)` therefore discharges `FC5Stmt` pointwise. -/

open Finset

namespace FiveAxioms.FC

open FiveAxioms.X

variable {K T d r : ℕ}

theorem cgap_readout (θ : L3W K T d) (x y : Fin d → ℝ) (t : Fin K) :
    cgap (θ.unemb (θ.ellf x)) (θ.unemb (θ.ellf y)) t =
      ∑ e, ((θ.gf e : ℝ) * ((θ.U e t : ℝ) - (∑ z, (θ.U e z : ℝ)) / K)) * (ln0 lnEps x e - ln0 lnEps y e) := by
  simp only [cgap, L3W.unemb, L3W.ellf]
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_comm, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have : ∀ z, ((θ.gf e : ℝ) * ln0 lnEps x e + θ.bf e) * θ.U e z - ((θ.gf e : ℝ) * ln0 lnEps y e + θ.bf e) * θ.U e z =
      (θ.gf e : ℝ) * (ln0 lnEps x e - ln0 lnEps y e) * θ.U e z := fun z => by ring
  simp_rw [this]
  rw [← Finset.mul_sum]; ring

theorem h2_mix (θ : L3W K T d) (c : Fin T → Fin K) (i : Fin T) :
    θ.h2 c i = mix (θ.toL2W.h1 c i) (fun j => θ.val2 (θ.toL2W.ell (θ.toL2W.h1 c j))) (θ.attn2 c i) := rfl

theorem hM2_mix (θ : L3W K T d) (V : Fin d → Fin r → ℚ) (c : Fin T → Fin K) (i : Fin T) :
    θ.hM2 V c i = mix (θ.toL2W.h1 c i) (fun j => θ.val2 (θ.toL2W.ell (θ.toL2W.h1 c j))) (csm (θ.sM2 V c) i) := rfl

/-- FC-T5 reduction: σ(h2)·cgap is exactly the attention-difference form plus the second-order LN remainder. -/
theorem fc5_reduce (θ : L3W K T d) (V : Fin d → Fin r → ℚ) (hd : 0 < d) (c : Fin T → Fin K) (i : Fin T) (t : Fin K) :
    let Vj := fun j => θ.val2 (θ.toL2W.ell (θ.toL2W.h1 c j))
    let x := θ.h2 c i
    let y := θ.hM2 V c i
    let rt := fun e => (θ.gf e : ℝ) * ((θ.U e t : ℝ) - (∑ z, (θ.U e z : ℝ)) / K)
    let m := (∑ e, rt e * cent y e) / sig lnEps y
    let g := fun j => ∑ e, cent y e * cent (Vj j) e
    let L := dotp (cent y) (fun e => cent x e - cent y e)
    let Q := X.nrm (fun e => cent x e - cent y e) ^ 2
    let ρ := L * (sig lnEps x - sig lnEps y) / (d * sig lnEps y * (sig lnEps x + sig lnEps y)) - Q / (d * (sig lnEps x + sig lnEps y))
    sig lnEps x * cgap (θ.netLogits c i) (θ.mech2Logits V c i) t =
      ∑ j, (θ.attn2 c i j - csm (θ.sM2 V c) i j) * (∑ e, rt e * cent (Vj j) e - m * g j / (d * sig lnEps y)) + m * ρ := by
  intro Vj x y rt m g L Q ρ
  have he : (0 : ℝ) < lnEps := by norm_num [lnEps]
  have key := core_identity lnEps he hd (θ.toL2W.h1 c i) Vj (θ.attn2 c i) (csm (θ.sM2 V c) i) rt
  simp only at key
  simp only [L3W.netLogits, L3W.mech2Logits]
  rw [cgap_readout]
  exact key

end FiveAxioms.FC
