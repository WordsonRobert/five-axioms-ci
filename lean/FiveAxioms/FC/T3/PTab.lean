import FiveAxioms.A8.S3.Data
import FiveAxioms.Defs
import FiveAxioms.ExplainDefs
import FiveAxioms.FC.Box
import FiveAxioms.FC.HSem
import FiveAxioms.FC.LNf
import FiveAxioms.FC.LP
import FiveAxioms.FC.OpNorm
import FiveAxioms.FC.PChk
import FiveAxioms.FC.PSem
import FiveAxioms.FC.RChk
import FiveAxioms.FC.RRow
import FiveAxioms.FC.RSem
import FiveAxioms.FC.Score
import FiveAxioms.FC.T3.Frames
import FiveAxioms.FC.T3.HTab
import FiveAxioms.FC.T3.H_Fq
import FiveAxioms.FC.T3.H_Fq_0
import FiveAxioms.FC.T3.H_Fq_1
import FiveAxioms.FC.T3.H_Fq_2
import FiveAxioms.FC.T3.H_Fq_3
import FiveAxioms.FC.T3.H_Fq_D
import FiveAxioms.FC.T3.H_Fr
import FiveAxioms.FC.T3.H_Fr_0
import FiveAxioms.FC.T3.H_Fr_1
import FiveAxioms.FC.T3.H_Fr_2
import FiveAxioms.FC.T3.H_Fr_3
import FiveAxioms.FC.T3.H_Fr_D
import FiveAxioms.FC.T3.H_al
import FiveAxioms.FC.T3.H_al_0
import FiveAxioms.FC.T3.H_al_1
import FiveAxioms.FC.T3.H_al_2
import FiveAxioms.FC.T3.H_al_3
import FiveAxioms.FC.T3.H_al_D
import FiveAxioms.FC.T3.H_be
import FiveAxioms.FC.T3.H_be_0
import FiveAxioms.FC.T3.H_be_1
import FiveAxioms.FC.T3.H_be_2
import FiveAxioms.FC.T3.H_be_3
import FiveAxioms.FC.T3.H_be_D
import FiveAxioms.FC.T3.H_pV
import FiveAxioms.FC.T3.H_pV_0
import FiveAxioms.FC.T3.H_pV_1
import FiveAxioms.FC.T3.H_pV_2
import FiveAxioms.FC.T3.H_pV_3
import FiveAxioms.FC.T3.H_pV_D
import FiveAxioms.FC.T3.H_qy
import FiveAxioms.FC.T3.H_qy_0
import FiveAxioms.FC.T3.H_qy_1
import FiveAxioms.FC.T3.H_qy_2
import FiveAxioms.FC.T3.H_qy_3
import FiveAxioms.FC.T3.H_qy_D
import FiveAxioms.FC.T3.NX_0
import FiveAxioms.FC.T3.NX_1
import FiveAxioms.FC.T3.NX_10
import FiveAxioms.FC.T3.NX_11
import FiveAxioms.FC.T3.NX_12
import FiveAxioms.FC.T3.NX_13
import FiveAxioms.FC.T3.NX_14
import FiveAxioms.FC.T3.NX_15
import FiveAxioms.FC.T3.NX_2
import FiveAxioms.FC.T3.NX_3
import FiveAxioms.FC.T3.NX_4
import FiveAxioms.FC.T3.NX_5
import FiveAxioms.FC.T3.NX_6
import FiveAxioms.FC.T3.NX_7
import FiveAxioms.FC.T3.NX_8
import FiveAxioms.FC.T3.NX_9
import FiveAxioms.FC.T3.NX_D
import FiveAxioms.FC.T3.PFrames
import FiveAxioms.FC.T3.P_0
import FiveAxioms.FC.T3.P_1
import FiveAxioms.FC.T3.P_2
import FiveAxioms.FC.T3.P_3
import FiveAxioms.FC.T3.P_D
import FiveAxioms.FC.T3.RFrames
import FiveAxioms.FC.T3.RTab
import FiveAxioms.FC.T3.R_0
import FiveAxioms.FC.T3.R_1
import FiveAxioms.FC.T3.R_10
import FiveAxioms.FC.T3.R_11
import FiveAxioms.FC.T3.R_12
import FiveAxioms.FC.T3.R_13
import FiveAxioms.FC.T3.R_14
import FiveAxioms.FC.T3.R_15
import FiveAxioms.FC.T3.R_16
import FiveAxioms.FC.T3.R_17
import FiveAxioms.FC.T3.R_18
import FiveAxioms.FC.T3.R_19
import FiveAxioms.FC.T3.R_2
import FiveAxioms.FC.T3.R_20
import FiveAxioms.FC.T3.R_21
import FiveAxioms.FC.T3.R_22
import FiveAxioms.FC.T3.R_23
import FiveAxioms.FC.T3.R_24
import FiveAxioms.FC.T3.R_25
import FiveAxioms.FC.T3.R_26
import FiveAxioms.FC.T3.R_27
import FiveAxioms.FC.T3.R_28
import FiveAxioms.FC.T3.R_29
import FiveAxioms.FC.T3.R_3
import FiveAxioms.FC.T3.R_30
import FiveAxioms.FC.T3.R_31
import FiveAxioms.FC.T3.R_32
import FiveAxioms.FC.T3.R_33
import FiveAxioms.FC.T3.R_34
import FiveAxioms.FC.T3.R_35
import FiveAxioms.FC.T3.R_36
import FiveAxioms.FC.T3.R_37
import FiveAxioms.FC.T3.R_38
import FiveAxioms.FC.T3.R_39
import FiveAxioms.FC.T3.R_4
import FiveAxioms.FC.T3.R_40
import FiveAxioms.FC.T3.R_41
import FiveAxioms.FC.T3.R_42
import FiveAxioms.FC.T3.R_43
import FiveAxioms.FC.T3.R_44
import FiveAxioms.FC.T3.R_45
import FiveAxioms.FC.T3.R_46
import FiveAxioms.FC.T3.R_47
import FiveAxioms.FC.T3.R_48
import FiveAxioms.FC.T3.R_49
import FiveAxioms.FC.T3.R_5
import FiveAxioms.FC.T3.R_50
import FiveAxioms.FC.T3.R_51
import FiveAxioms.FC.T3.R_52
import FiveAxioms.FC.T3.R_53
import FiveAxioms.FC.T3.R_54
import FiveAxioms.FC.T3.R_55
import FiveAxioms.FC.T3.R_56
import FiveAxioms.FC.T3.R_57
import FiveAxioms.FC.T3.R_58
import FiveAxioms.FC.T3.R_59
import FiveAxioms.FC.T3.R_6
import FiveAxioms.FC.T3.R_60
import FiveAxioms.FC.T3.R_61
import FiveAxioms.FC.T3.R_62
import FiveAxioms.FC.T3.R_7
import FiveAxioms.FC.T3.R_8
import FiveAxioms.FC.T3.R_9
import FiveAxioms.FC.T3.R_D
import FiveAxioms.FC.T3.VFrames
import FiveAxioms.FC.T3.VTab
import FiveAxioms.FC.T3.V_Fq_0
import FiveAxioms.FC.T3.V_Fq_1
import FiveAxioms.FC.T3.V_Fq_2
import FiveAxioms.FC.T3.V_Fq_3
import FiveAxioms.FC.T3.V_Fq_D
import FiveAxioms.FC.T3.V_Fr_0
import FiveAxioms.FC.T3.V_Fr_1
import FiveAxioms.FC.T3.V_Fr_2
import FiveAxioms.FC.T3.V_Fr_3
import FiveAxioms.FC.T3.V_Fr_D
import FiveAxioms.FC.T3.V_al_0
import FiveAxioms.FC.T3.V_al_1
import FiveAxioms.FC.T3.V_al_2
import FiveAxioms.FC.T3.V_al_3
import FiveAxioms.FC.T3.V_al_D
import FiveAxioms.FC.T3.V_be_0
import FiveAxioms.FC.T3.V_be_1
import FiveAxioms.FC.T3.V_be_2
import FiveAxioms.FC.T3.V_be_3
import FiveAxioms.FC.T3.V_be_D
import FiveAxioms.FC.T3.V_pV_0
import FiveAxioms.FC.T3.V_pV_1
import FiveAxioms.FC.T3.V_pV_2
import FiveAxioms.FC.T3.V_pV_3
import FiveAxioms.FC.T3.V_pV_D
import FiveAxioms.FC.T3.V_qy_0
import FiveAxioms.FC.T3.V_qy_1
import FiveAxioms.FC.T3.V_qy_2
import FiveAxioms.FC.T3.V_qy_3
import FiveAxioms.FC.T3.V_qy_D
import FiveAxioms.FC.TabChk
import FiveAxioms.FC.VChk
import FiveAxioms.FC.VRow
import FiveAxioms.FC.VSem
import FiveAxioms.FC.W3
import FiveAxioms.FCDefs
import FiveAxioms.L2BDefs

/-! FC6 psi1 and nv1 tables, seed 3: for every (x, j), |psi1_k − ln0(e0) · UQ_k| and |nv1 − ‖cent v1 − c1‖| within their radii. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T3
open FiveAxioms FiveAxioms.X FiveAxioms.FC.Tab

theorem C1_len : C1.length = 64 := by decide +kernel
theorem UQ_len : UQ.length = 16 := by decide +kernel
theorem UQ_col : ∀ k : Fin 16, (UQ.getD k.val []).length = 64 := by decide +kernel
/-- stored P-record entry `idx` of atom `n`, scale 2^-SB. -/
noncomputable def pvv (n idx SB : ℕ) : ℝ := ((unpk P_WB P_OFF 20 (PP.getD n 0)).getD idx 0 : ℝ) / 2 ^ SB
theorem P_rows (n : ℕ) (hn : n < AT.length) :
    ∃ hP : n < PP.length, (match ((AT[n]'hn), PP[n]) with
      | (xj, p) => chkSig 35 128 (cent64 (e0 xj.1 xj.2)) (SIG.getD (xj.1 * 63 + xj.2) (0, 0)).1 (SIG.getD (xj.1 * 63 + xj.2) (0, 0)).2 &&
        chkPCore 128 35 124 82 148 113 63 P_RP P_RV UQ (SIG.getD (xj.1 * 63 + xj.2) (0, 0)).1 (SIG.getD (xj.1 * 63 + xj.2) (0, 0)).2
          (cent64 (e0 xj.1 xj.2)) (mkY0 0 41 CC C1) (unpk NX_WB NX_OFF 64 (NX.getD (xj.1 * 63 + xj.2) 0))
          ((unpk P_WB P_OFF 20 p).getD 0 0) ((unpk P_WB P_OFF 20 p).getD 1 0) ((unpk P_WB P_OFF 20 p).getD 2 0)
          ((unpk P_WB P_OFF 20 p).getD 3 0) ((unpk P_WB P_OFF 20 p).drop 4)) = true :=
  zipAll_chunk _ AT PP 32 16 (by simp [AT]) (by
    intro c hc
    interval_cases c
    exacts [P_0.ok0, P_0.ok1, P_0.ok2, P_0.ok3, P_1.ok4, P_1.ok5, P_1.ok6, P_1.ok7, P_2.ok8, P_2.ok9, P_2.ok10, P_2.ok11, P_3.ok12, P_3.ok13, P_3.ok14, P_3.ok15]) n hn
/-- **psi1 and nv1 certified** (radii psi1 1.492e-16, nv1 6.072e-16). -/
theorem P_sound (x : Fin 8) (j : Fin 63) :
    (∀ k : Fin 16, |pvv (x.val * 63 + j.val) (4 + k.val) 82 - ∑ e : Fin 64, ln0 lnEps (W.θ3.toL2W.e0 x j) e * colR UQ 124 k.val e| ≤
      (P_RP : ℝ) / 2 ^ 82) ∧
    |pvv (x.val * 63 + j.val) 3 63 - X.nrm (fun e => cent (W.θ3.toL2W.v1 x j) e - lR C1 72 e)| ≤ (P_RV : ℝ) / 2 ^ 63 := by
  set n := x.val * 63 + j.val with hn_def
  have hn : n < AT.length := by simp only [AT, List.length_map, List.length_range]; omega
  obtain ⟨hP, h⟩ := P_rows n hn
  have hAT : (AT[n]'hn) = (x.val, j.val) := by
    simp only [AT, List.getElem_map, List.getElem_range]
    rw [show n / 63 = x.val by omega, show n % 63 = j.val by omega]
  simp only [hAT, Bool.and_eq_true] at h
  obtain ⟨hsig, hcore⟩ := h
  obtain ⟨hNP, hNX⟩ := NX_rows n hn
  simp only [hAT] at hNX
  rw [getD_eq NX 0 n hNP] at hcore
  have hr : ∀ idx, pvv n idx = fun SB => ((unpk P_WB P_OFF 20 (PP[n]'hP)).getD idx 0 : ℝ) / 2 ^ SB := fun idx => by
    funext SB; simp only [pvv, getD_eq PP 0 n hP]
  obtain ⟨t1, t2⟩ := prow_sound (e0 x.val j.val) G1 B1 CC C1 _ WV1 WO1 WV1T WO1T UQ
    35 26 32 38 37 72 128 148 113 124 82 63 0 41 P_RP P_RV _ _ _ _ _ _ _
    (e0_len x j) G1_len B1_len C1_len WV1_len WO1_len WV1T_eq WO1T_eq CC_ok
    (by rw [hNX]) (by norm_num) (by norm_num) (by norm_num) hsig hcore
    _ (e0_lR x j) _ _ g_lR b_lR _ _ Wv_eq Wo_eq
  refine ⟨?_, ?_⟩
  · intro k
    have hk : k.val < UQ.length := by rw [UQ_len]; exact k.isLt
    have hk' : k.val < ((unpk P_WB P_OFF 20 (PP[n]'hP)).drop 4).length := by simp only [List.length_drop, unpk_length]; omega
    have hlen : (UQ[k.val]'hk).length = 64 := by rw [← getD_eq UQ [] k.val hk]; exact UQ_col k
    have t := t1 k.val hk hk' hlen
    rw [hr]
    have e1 : ∀ h, ((unpk P_WB P_OFF 20 (PP[n]'hP)).drop 4)[k.val]'h = (unpk P_WB P_OFF 20 (PP[n]'hP)).getD (4 + k.val) 0 := by
      intro h; rw [List.getElem_drop, getD_eq _ 0 (4 + k.val) (by simp only [unpk_length]; omega)]
    have e2 : ∀ e : Fin 64, colR UQ 124 k.val e = lR (UQ[k.val]'hk) 124 e := fun e => by simp only [colR, lR, getD_eq UQ [] k.val hk]
    rw [e1] at t; simp only [e2]; exact t
  · rw [hr]; exact t2

end FiveAxioms.FC.T3
