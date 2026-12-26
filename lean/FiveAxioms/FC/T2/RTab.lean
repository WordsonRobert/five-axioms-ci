import FiveAxioms.A8.S2.Data
import FiveAxioms.Defs
import FiveAxioms.ExplainDefs
import FiveAxioms.FC.Box
import FiveAxioms.FC.HSem
import FiveAxioms.FC.LNf
import FiveAxioms.FC.LP
import FiveAxioms.FC.OpNorm
import FiveAxioms.FC.RChk
import FiveAxioms.FC.RRow
import FiveAxioms.FC.RSem
import FiveAxioms.FC.Score
import FiveAxioms.FC.T2.Frames
import FiveAxioms.FC.T2.HTab
import FiveAxioms.FC.T2.H_Fq
import FiveAxioms.FC.T2.H_Fq_0
import FiveAxioms.FC.T2.H_Fq_1
import FiveAxioms.FC.T2.H_Fq_2
import FiveAxioms.FC.T2.H_Fq_3
import FiveAxioms.FC.T2.H_Fq_D
import FiveAxioms.FC.T2.H_Fr
import FiveAxioms.FC.T2.H_Fr_0
import FiveAxioms.FC.T2.H_Fr_1
import FiveAxioms.FC.T2.H_Fr_2
import FiveAxioms.FC.T2.H_Fr_3
import FiveAxioms.FC.T2.H_Fr_D
import FiveAxioms.FC.T2.H_al
import FiveAxioms.FC.T2.H_al_0
import FiveAxioms.FC.T2.H_al_1
import FiveAxioms.FC.T2.H_al_2
import FiveAxioms.FC.T2.H_al_3
import FiveAxioms.FC.T2.H_al_D
import FiveAxioms.FC.T2.H_be
import FiveAxioms.FC.T2.H_be_0
import FiveAxioms.FC.T2.H_be_1
import FiveAxioms.FC.T2.H_be_2
import FiveAxioms.FC.T2.H_be_3
import FiveAxioms.FC.T2.H_be_D
import FiveAxioms.FC.T2.H_pV
import FiveAxioms.FC.T2.H_pV_0
import FiveAxioms.FC.T2.H_pV_1
import FiveAxioms.FC.T2.H_pV_2
import FiveAxioms.FC.T2.H_pV_3
import FiveAxioms.FC.T2.H_pV_D
import FiveAxioms.FC.T2.H_qy
import FiveAxioms.FC.T2.H_qy_0
import FiveAxioms.FC.T2.H_qy_1
import FiveAxioms.FC.T2.H_qy_2
import FiveAxioms.FC.T2.H_qy_3
import FiveAxioms.FC.T2.H_qy_D
import FiveAxioms.FC.T2.NX_0
import FiveAxioms.FC.T2.NX_1
import FiveAxioms.FC.T2.NX_10
import FiveAxioms.FC.T2.NX_11
import FiveAxioms.FC.T2.NX_12
import FiveAxioms.FC.T2.NX_13
import FiveAxioms.FC.T2.NX_14
import FiveAxioms.FC.T2.NX_15
import FiveAxioms.FC.T2.NX_2
import FiveAxioms.FC.T2.NX_3
import FiveAxioms.FC.T2.NX_4
import FiveAxioms.FC.T2.NX_5
import FiveAxioms.FC.T2.NX_6
import FiveAxioms.FC.T2.NX_7
import FiveAxioms.FC.T2.NX_8
import FiveAxioms.FC.T2.NX_9
import FiveAxioms.FC.T2.NX_D
import FiveAxioms.FC.T2.RFrames
import FiveAxioms.FC.T2.R_0
import FiveAxioms.FC.T2.R_1
import FiveAxioms.FC.T2.R_10
import FiveAxioms.FC.T2.R_11
import FiveAxioms.FC.T2.R_12
import FiveAxioms.FC.T2.R_13
import FiveAxioms.FC.T2.R_14
import FiveAxioms.FC.T2.R_15
import FiveAxioms.FC.T2.R_16
import FiveAxioms.FC.T2.R_17
import FiveAxioms.FC.T2.R_18
import FiveAxioms.FC.T2.R_19
import FiveAxioms.FC.T2.R_2
import FiveAxioms.FC.T2.R_20
import FiveAxioms.FC.T2.R_21
import FiveAxioms.FC.T2.R_22
import FiveAxioms.FC.T2.R_23
import FiveAxioms.FC.T2.R_24
import FiveAxioms.FC.T2.R_25
import FiveAxioms.FC.T2.R_26
import FiveAxioms.FC.T2.R_27
import FiveAxioms.FC.T2.R_28
import FiveAxioms.FC.T2.R_29
import FiveAxioms.FC.T2.R_3
import FiveAxioms.FC.T2.R_30
import FiveAxioms.FC.T2.R_31
import FiveAxioms.FC.T2.R_32
import FiveAxioms.FC.T2.R_33
import FiveAxioms.FC.T2.R_34
import FiveAxioms.FC.T2.R_35
import FiveAxioms.FC.T2.R_36
import FiveAxioms.FC.T2.R_37
import FiveAxioms.FC.T2.R_38
import FiveAxioms.FC.T2.R_39
import FiveAxioms.FC.T2.R_4
import FiveAxioms.FC.T2.R_40
import FiveAxioms.FC.T2.R_41
import FiveAxioms.FC.T2.R_42
import FiveAxioms.FC.T2.R_43
import FiveAxioms.FC.T2.R_44
import FiveAxioms.FC.T2.R_45
import FiveAxioms.FC.T2.R_46
import FiveAxioms.FC.T2.R_47
import FiveAxioms.FC.T2.R_48
import FiveAxioms.FC.T2.R_49
import FiveAxioms.FC.T2.R_5
import FiveAxioms.FC.T2.R_50
import FiveAxioms.FC.T2.R_51
import FiveAxioms.FC.T2.R_52
import FiveAxioms.FC.T2.R_53
import FiveAxioms.FC.T2.R_54
import FiveAxioms.FC.T2.R_55
import FiveAxioms.FC.T2.R_56
import FiveAxioms.FC.T2.R_57
import FiveAxioms.FC.T2.R_58
import FiveAxioms.FC.T2.R_59
import FiveAxioms.FC.T2.R_6
import FiveAxioms.FC.T2.R_60
import FiveAxioms.FC.T2.R_61
import FiveAxioms.FC.T2.R_62
import FiveAxioms.FC.T2.R_7
import FiveAxioms.FC.T2.R_8
import FiveAxioms.FC.T2.R_9
import FiveAxioms.FC.T2.R_D
import FiveAxioms.FC.T2.VFrames
import FiveAxioms.FC.T2.VTab
import FiveAxioms.FC.T2.V_Fq_0
import FiveAxioms.FC.T2.V_Fq_1
import FiveAxioms.FC.T2.V_Fq_2
import FiveAxioms.FC.T2.V_Fq_3
import FiveAxioms.FC.T2.V_Fq_D
import FiveAxioms.FC.T2.V_Fr_0
import FiveAxioms.FC.T2.V_Fr_1
import FiveAxioms.FC.T2.V_Fr_2
import FiveAxioms.FC.T2.V_Fr_3
import FiveAxioms.FC.T2.V_Fr_D
import FiveAxioms.FC.T2.V_al_0
import FiveAxioms.FC.T2.V_al_1
import FiveAxioms.FC.T2.V_al_2
import FiveAxioms.FC.T2.V_al_3
import FiveAxioms.FC.T2.V_al_D
import FiveAxioms.FC.T2.V_be_0
import FiveAxioms.FC.T2.V_be_1
import FiveAxioms.FC.T2.V_be_2
import FiveAxioms.FC.T2.V_be_3
import FiveAxioms.FC.T2.V_be_D
import FiveAxioms.FC.T2.V_pV_0
import FiveAxioms.FC.T2.V_pV_1
import FiveAxioms.FC.T2.V_pV_2
import FiveAxioms.FC.T2.V_pV_3
import FiveAxioms.FC.T2.V_pV_D
import FiveAxioms.FC.T2.V_qy_0
import FiveAxioms.FC.T2.V_qy_1
import FiveAxioms.FC.T2.V_qy_2
import FiveAxioms.FC.T2.V_qy_3
import FiveAxioms.FC.T2.V_qy_D
import FiveAxioms.FC.TabChk
import FiveAxioms.FC.VChk
import FiveAxioms.FC.VRow
import FiveAxioms.FC.VSem
import FiveAxioms.FC.W2
import FiveAxioms.FCDefs
import FiveAxioms.L2BDefs

/-! FC6 R-atom tables, seed 2: for every (a, b, j), R1 = e0(b, j) + v1(a, j − 1) (`L2W.e0`, `L2W.v1`; j − 1 natural),
|nPR − ‖cent R1‖|, |sR − σ(R1)| and |nRa_k − ln0(R1) · al_k| are within their radii. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T2
open FiveAxioms FiveAxioms.X FiveAxioms.FC.Tab

/-- the layer-2 input of FC-DEF-E's R atoms. -/
noncomputable def R1θ (a b : Fin 8) (j : Fin 63) : Fin 64 → ℝ :=
  fun e => W.θ2.toL2W.e0 b j e + W.θ2.toL2W.v1 a ⟨j.val - 1, by omega⟩ e
/-- stored R-record entry `idx` of atom `n`, scale 2^-SB. -/
noncomputable def rv (n idx SB : ℕ) : ℝ := ((unpk R_WB R_OFF 23 (RP.getD n 0)).getD idx 0 : ℝ) / 2 ^ SB
theorem NX_rows (n : ℕ) (hn : n < AT.length) :
    ∃ hP : n < NX.length, unpk NX_WB NX_OFF 64 NX[n] = cent64 (matvecL WO1T (matvecL WV1T (hadL G1 (cent64 (e0 (AT[n]'hn).1 (AT[n]'hn).2))))) := by
  obtain ⟨hP, h⟩ := zipAll_chunk _ AT NX 8 63 (by simp [AT]) (by
    intro c hc
    interval_cases c
    exacts [NX_0.ok0, NX_0.ok1, NX_0.ok2, NX_0.ok3, NX_1.ok4, NX_1.ok5, NX_1.ok6, NX_1.ok7, NX_2.ok8, NX_2.ok9, NX_2.ok10, NX_2.ok11, NX_3.ok12, NX_3.ok13, NX_3.ok14, NX_3.ok15, NX_4.ok16, NX_4.ok17, NX_4.ok18, NX_4.ok19, NX_5.ok20, NX_5.ok21, NX_5.ok22, NX_5.ok23, NX_6.ok24, NX_6.ok25, NX_6.ok26, NX_6.ok27, NX_7.ok28, NX_7.ok29, NX_7.ok30, NX_7.ok31, NX_8.ok32, NX_8.ok33, NX_8.ok34, NX_8.ok35, NX_9.ok36, NX_9.ok37, NX_9.ok38, NX_9.ok39, NX_10.ok40, NX_10.ok41, NX_10.ok42, NX_10.ok43, NX_11.ok44, NX_11.ok45, NX_11.ok46, NX_11.ok47, NX_12.ok48, NX_12.ok49, NX_12.ok50, NX_12.ok51, NX_13.ok52, NX_13.ok53, NX_13.ok54, NX_13.ok55, NX_14.ok56, NX_14.ok57, NX_14.ok58, NX_14.ok59, NX_15.ok60, NX_15.ok61, NX_15.ok62]) n hn
  simp only [beq_iff_eq] at h
  exact ⟨hP, h⟩
theorem R_rows (n : ℕ) (hn : n < AR.length) :
    ∃ hP : n < RP.length, (match ((AR[n]'hn), RP[n]) with
      | (abj, p) => chkSig 35 128 (cent64 (e0 abj.1 (abj.2.2 - 1))) (SIG.getD (abj.1 * 63 + (abj.2.2 - 1)) (0, 0)).1
          (SIG.getD (abj.1 * 63 + (abj.2.2 - 1)) (0, 0)).2 &&
        chkRCore 128 150 114 64 65 62 72 R_RS R_RN R_RA AL (SIG.getD (abj.1 * 63 + (abj.2.2 - 1)) (0, 0)).1
          (SIG.getD (abj.1 * 63 + (abj.2.2 - 1)) (0, 0)).2 (mkX0 73 0 CC (e0 abj.2.1 abj.2.2))
          (unpk NX_WB NX_OFF 64 (NX.getD (abj.1 * 63 + (abj.2.2 - 1)) 0))
          ((unpk R_WB R_OFF 23 p).getD 0 0) ((unpk R_WB R_OFF 23 p).getD 1 0) ((unpk R_WB R_OFF 23 p).getD 2 0)
          ((unpk R_WB R_OFF 23 p).getD 3 0) ((unpk R_WB R_OFF 23 p).getD 4 0) ((unpk R_WB R_OFF 23 p).getD 5 0)
          ((unpk R_WB R_OFF 23 p).getD 6 0) ((unpk R_WB R_OFF 23 p).drop 7)) = true :=
  zipAll_chunk _ AR RP 16 252 (by simp [AR]) (by
    intro c hc
    interval_cases c
    exacts [R_0.ok0, R_0.ok1, R_0.ok2, R_0.ok3, R_1.ok4, R_1.ok5, R_1.ok6, R_1.ok7, R_2.ok8, R_2.ok9, R_2.ok10, R_2.ok11, R_3.ok12, R_3.ok13, R_3.ok14, R_3.ok15, R_4.ok16, R_4.ok17, R_4.ok18, R_4.ok19, R_5.ok20, R_5.ok21, R_5.ok22, R_5.ok23, R_6.ok24, R_6.ok25, R_6.ok26, R_6.ok27, R_7.ok28, R_7.ok29, R_7.ok30, R_7.ok31, R_8.ok32, R_8.ok33, R_8.ok34, R_8.ok35, R_9.ok36, R_9.ok37, R_9.ok38, R_9.ok39, R_10.ok40, R_10.ok41, R_10.ok42, R_10.ok43, R_11.ok44, R_11.ok45, R_11.ok46, R_11.ok47, R_12.ok48, R_12.ok49, R_12.ok50, R_12.ok51, R_13.ok52, R_13.ok53, R_13.ok54, R_13.ok55, R_14.ok56, R_14.ok57, R_14.ok58, R_14.ok59, R_15.ok60, R_15.ok61, R_15.ok62, R_15.ok63, R_16.ok64, R_16.ok65, R_16.ok66, R_16.ok67, R_17.ok68, R_17.ok69, R_17.ok70, R_17.ok71, R_18.ok72, R_18.ok73, R_18.ok74, R_18.ok75, R_19.ok76, R_19.ok77, R_19.ok78, R_19.ok79, R_20.ok80, R_20.ok81, R_20.ok82, R_20.ok83, R_21.ok84, R_21.ok85, R_21.ok86, R_21.ok87, R_22.ok88, R_22.ok89, R_22.ok90, R_22.ok91, R_23.ok92, R_23.ok93, R_23.ok94, R_23.ok95, R_24.ok96, R_24.ok97, R_24.ok98, R_24.ok99, R_25.ok100, R_25.ok101, R_25.ok102, R_25.ok103, R_26.ok104, R_26.ok105, R_26.ok106, R_26.ok107, R_27.ok108, R_27.ok109, R_27.ok110, R_27.ok111, R_28.ok112, R_28.ok113, R_28.ok114, R_28.ok115, R_29.ok116, R_29.ok117, R_29.ok118, R_29.ok119, R_30.ok120, R_30.ok121, R_30.ok122, R_30.ok123, R_31.ok124, R_31.ok125, R_31.ok126, R_31.ok127, R_32.ok128, R_32.ok129, R_32.ok130, R_32.ok131, R_33.ok132, R_33.ok133, R_33.ok134, R_33.ok135, R_34.ok136, R_34.ok137, R_34.ok138, R_34.ok139, R_35.ok140, R_35.ok141, R_35.ok142, R_35.ok143, R_36.ok144, R_36.ok145, R_36.ok146, R_36.ok147, R_37.ok148, R_37.ok149, R_37.ok150, R_37.ok151, R_38.ok152, R_38.ok153, R_38.ok154, R_38.ok155, R_39.ok156, R_39.ok157, R_39.ok158, R_39.ok159, R_40.ok160, R_40.ok161, R_40.ok162, R_40.ok163, R_41.ok164, R_41.ok165, R_41.ok166, R_41.ok167, R_42.ok168, R_42.ok169, R_42.ok170, R_42.ok171, R_43.ok172, R_43.ok173, R_43.ok174, R_43.ok175, R_44.ok176, R_44.ok177, R_44.ok178, R_44.ok179, R_45.ok180, R_45.ok181, R_45.ok182, R_45.ok183, R_46.ok184, R_46.ok185, R_46.ok186, R_46.ok187, R_47.ok188, R_47.ok189, R_47.ok190, R_47.ok191, R_48.ok192, R_48.ok193, R_48.ok194, R_48.ok195, R_49.ok196, R_49.ok197, R_49.ok198, R_49.ok199, R_50.ok200, R_50.ok201, R_50.ok202, R_50.ok203, R_51.ok204, R_51.ok205, R_51.ok206, R_51.ok207, R_52.ok208, R_52.ok209, R_52.ok210, R_52.ok211, R_53.ok212, R_53.ok213, R_53.ok214, R_53.ok215, R_54.ok216, R_54.ok217, R_54.ok218, R_54.ok219, R_55.ok220, R_55.ok221, R_55.ok222, R_55.ok223, R_56.ok224, R_56.ok225, R_56.ok226, R_56.ok227, R_57.ok228, R_57.ok229, R_57.ok230, R_57.ok231, R_58.ok232, R_58.ok233, R_58.ok234, R_58.ok235, R_59.ok236, R_59.ok237, R_59.ok238, R_59.ok239, R_60.ok240, R_60.ok241, R_60.ok242, R_60.ok243, R_61.ok244, R_61.ok245, R_61.ok246, R_61.ok247, R_62.ok248, R_62.ok249, R_62.ok250, R_62.ok251]) n hn
/-- **R atoms certified** (radii sR 7.568e-17, nPR 6.089e-16, nRa 1.644e-15, each ≤ R_R*/2^SB). -/
theorem R_sound (a b : Fin 8) (j : Fin 63) :
    |rv (a.val * 504 + b.val * 63 + j.val) 6 62 - X.nrm (cent (R1θ a b j))| ≤ (R_RN : ℝ) / 2 ^ 62 ∧
    |rv (a.val * 504 + b.val * 63 + j.val) 5 65 - sig lnEps (R1θ a b j)| ≤ (R_RS : ℝ) / 2 ^ 65 ∧
    ∀ k : Fin 16, |rv (a.val * 504 + b.val * 63 + j.val) (7 + k.val) 72 -
      ∑ e : Fin 64, ln0 lnEps (R1θ a b j) e * colR AL 64 k.val e| ≤ (R_RA : ℝ) / 2 ^ 72 := by
  set n := a.val * 504 + b.val * 63 + j.val with hn_def
  have hn : n < AR.length := by simp only [AR, List.length_map, List.length_range]; omega
  obtain ⟨hP, h⟩ := R_rows n hn
  have hAR : (AR[n]'hn) = (a.val, b.val, j.val) := by
    simp only [AR, List.getElem_map, List.getElem_range]
    rw [show n / 504 = a.val by omega, show n / 63 % 8 = b.val by omega, show n % 63 = j.val by omega]
  simp only [hAR, Bool.and_eq_true] at h
  obtain ⟨hsig, hcore⟩ := h
  set i : Fin 63 := ⟨j.val - 1, by omega⟩ with hi_def
  set m := a.val * 63 + (j.val - 1) with hm_def
  have hm : m < AT.length := by simp only [AT, List.length_map, List.length_range]; omega
  obtain ⟨hNP, hNX⟩ := NX_rows m hm
  have hAT : (AT[m]'hm) = (a.val, j.val - 1) := by
    simp only [AT, List.getElem_map, List.getElem_range]
    rw [show m / 63 = a.val by omega, show m % 63 = j.val - 1 by omega]
  rw [hAT] at hNX
  rw [getD_eq NX 0 m hNP] at hcore
  have hr : ∀ idx, rv n idx = fun SB => ((unpk R_WB R_OFF 23 (RP[n]'hP)).getD idx 0 : ℝ) / 2 ^ SB := fun idx => by
    funext SB; simp only [rv, getD_eq RP 0 n hP]
  have := rrow_sound (e0 a.val (j.val - 1)) (e0 b.val j.val) G1 B1 CC _ WV1 WO1 WV1T WO1T AL
    35 27 32 38 38 128 150 114 64 65 62 72 73 0 R_RS R_RN R_RA _ _ _ _ _ _ _ _ _ _
    (e0_len a i) (e0_len b j) G1_len B1_len WV1_len WO1_len WV1T_eq WO1T_eq CC_ok
    (by rw [hNX]) (by norm_num) (by norm_num) (by norm_num) hsig hcore
    _ _ (e0_lR a i) (e0_lR b j) _ _ g_lR b_lR _ _ Wv_eq Wo_eq
  obtain ⟨t1, t2, t3⟩ := this
  refine ⟨?_, ?_, ?_⟩
  · rw [hr]; exact t1
  · rw [hr]; exact t2
  · intro k
    have hk : k.val < AL.length := by rw [AL_len]; exact k.isLt
    have hk' : k.val < ((unpk R_WB R_OFF 23 (RP[n]'hP)).drop 7).length := by simp only [List.length_drop, unpk_length]; omega
    have hlen : (AL[k.val]'hk).length = 64 := by rw [← getD_eq AL [] k.val hk]; exact VAL_col k
    have t := t3 k.val hk hk' hlen
    rw [hr]
    have e1 : ∀ h, ((unpk R_WB R_OFF 23 (RP[n]'hP)).drop 7)[k.val]'h = (unpk R_WB R_OFF 23 (RP[n]'hP)).getD (7 + k.val) 0 := by
      intro h; rw [List.getElem_drop, getD_eq _ 0 (7 + k.val) (by simp only [unpk_length]; omega)]
    have e2 : ∀ e : Fin 64, colR AL 64 k.val e = lR (AL[k.val]'hk) 64 e := fun e => by simp only [colR, lR, getD_eq AL [] k.val hk]
    rw [e1] at t; simp only [e2]; exact t

end FiveAxioms.FC.T2
