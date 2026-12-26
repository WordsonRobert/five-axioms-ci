import FiveAxioms.A8.S4.Data
import FiveAxioms.Defs
import FiveAxioms.ExplainDefs
import FiveAxioms.FC.Box
import FiveAxioms.FC.EAlg
import FiveAxioms.FC.EChk
import FiveAxioms.FC.ESem
import FiveAxioms.FC.HSem
import FiveAxioms.FC.LNf
import FiveAxioms.FC.LP
import FiveAxioms.FC.OpNorm
import FiveAxioms.FC.RChk
import FiveAxioms.FC.RRow
import FiveAxioms.FC.RSem
import FiveAxioms.FC.Score
import FiveAxioms.FC.T4.EFrames
import FiveAxioms.FC.T4.EM_0
import FiveAxioms.FC.T4.EM_1
import FiveAxioms.FC.T4.EM_2
import FiveAxioms.FC.T4.EM_3
import FiveAxioms.FC.T4.EM_4
import FiveAxioms.FC.T4.EM_5
import FiveAxioms.FC.T4.EM_6
import FiveAxioms.FC.T4.EM_7
import FiveAxioms.FC.T4.ES_0
import FiveAxioms.FC.T4.ES_1
import FiveAxioms.FC.T4.ES_2
import FiveAxioms.FC.T4.ES_3
import FiveAxioms.FC.T4.ES_4
import FiveAxioms.FC.T4.ES_5
import FiveAxioms.FC.T4.ES_6
import FiveAxioms.FC.T4.ES_7
import FiveAxioms.FC.T4.ES_8
import FiveAxioms.FC.T4.ESab_0
import FiveAxioms.FC.T4.ESab_1
import FiveAxioms.FC.T4.ESab_2
import FiveAxioms.FC.T4.ESab_3
import FiveAxioms.FC.T4.ESab_4
import FiveAxioms.FC.T4.ESab_5
import FiveAxioms.FC.T4.ESab_6
import FiveAxioms.FC.T4.ESab_7
import FiveAxioms.FC.T4.EZ_0
import FiveAxioms.FC.T4.EZ_1
import FiveAxioms.FC.T4.EZ_10
import FiveAxioms.FC.T4.EZ_11
import FiveAxioms.FC.T4.EZ_12
import FiveAxioms.FC.T4.EZ_13
import FiveAxioms.FC.T4.EZ_14
import FiveAxioms.FC.T4.EZ_15
import FiveAxioms.FC.T4.EZ_16
import FiveAxioms.FC.T4.EZ_17
import FiveAxioms.FC.T4.EZ_18
import FiveAxioms.FC.T4.EZ_19
import FiveAxioms.FC.T4.EZ_2
import FiveAxioms.FC.T4.EZ_20
import FiveAxioms.FC.T4.EZ_21
import FiveAxioms.FC.T4.EZ_22
import FiveAxioms.FC.T4.EZ_23
import FiveAxioms.FC.T4.EZ_24
import FiveAxioms.FC.T4.EZ_25
import FiveAxioms.FC.T4.EZ_26
import FiveAxioms.FC.T4.EZ_27
import FiveAxioms.FC.T4.EZ_28
import FiveAxioms.FC.T4.EZ_29
import FiveAxioms.FC.T4.EZ_3
import FiveAxioms.FC.T4.EZ_30
import FiveAxioms.FC.T4.EZ_31
import FiveAxioms.FC.T4.EZ_4
import FiveAxioms.FC.T4.EZ_5
import FiveAxioms.FC.T4.EZ_6
import FiveAxioms.FC.T4.EZ_7
import FiveAxioms.FC.T4.EZ_8
import FiveAxioms.FC.T4.EZ_9
import FiveAxioms.FC.T4.E_0
import FiveAxioms.FC.T4.E_1
import FiveAxioms.FC.T4.E_10
import FiveAxioms.FC.T4.E_100
import FiveAxioms.FC.T4.E_101
import FiveAxioms.FC.T4.E_102
import FiveAxioms.FC.T4.E_103
import FiveAxioms.FC.T4.E_104
import FiveAxioms.FC.T4.E_105
import FiveAxioms.FC.T4.E_106
import FiveAxioms.FC.T4.E_107
import FiveAxioms.FC.T4.E_108
import FiveAxioms.FC.T4.E_109
import FiveAxioms.FC.T4.E_11
import FiveAxioms.FC.T4.E_110
import FiveAxioms.FC.T4.E_111
import FiveAxioms.FC.T4.E_112
import FiveAxioms.FC.T4.E_113
import FiveAxioms.FC.T4.E_114
import FiveAxioms.FC.T4.E_115
import FiveAxioms.FC.T4.E_116
import FiveAxioms.FC.T4.E_117
import FiveAxioms.FC.T4.E_118
import FiveAxioms.FC.T4.E_119
import FiveAxioms.FC.T4.E_12
import FiveAxioms.FC.T4.E_120
import FiveAxioms.FC.T4.E_121
import FiveAxioms.FC.T4.E_122
import FiveAxioms.FC.T4.E_123
import FiveAxioms.FC.T4.E_124
import FiveAxioms.FC.T4.E_125
import FiveAxioms.FC.T4.E_13
import FiveAxioms.FC.T4.E_14
import FiveAxioms.FC.T4.E_15
import FiveAxioms.FC.T4.E_16
import FiveAxioms.FC.T4.E_17
import FiveAxioms.FC.T4.E_18
import FiveAxioms.FC.T4.E_19
import FiveAxioms.FC.T4.E_2
import FiveAxioms.FC.T4.E_20
import FiveAxioms.FC.T4.E_21
import FiveAxioms.FC.T4.E_22
import FiveAxioms.FC.T4.E_23
import FiveAxioms.FC.T4.E_24
import FiveAxioms.FC.T4.E_25
import FiveAxioms.FC.T4.E_26
import FiveAxioms.FC.T4.E_27
import FiveAxioms.FC.T4.E_28
import FiveAxioms.FC.T4.E_29
import FiveAxioms.FC.T4.E_3
import FiveAxioms.FC.T4.E_30
import FiveAxioms.FC.T4.E_31
import FiveAxioms.FC.T4.E_32
import FiveAxioms.FC.T4.E_33
import FiveAxioms.FC.T4.E_34
import FiveAxioms.FC.T4.E_35
import FiveAxioms.FC.T4.E_36
import FiveAxioms.FC.T4.E_37
import FiveAxioms.FC.T4.E_38
import FiveAxioms.FC.T4.E_39
import FiveAxioms.FC.T4.E_4
import FiveAxioms.FC.T4.E_40
import FiveAxioms.FC.T4.E_41
import FiveAxioms.FC.T4.E_42
import FiveAxioms.FC.T4.E_43
import FiveAxioms.FC.T4.E_44
import FiveAxioms.FC.T4.E_45
import FiveAxioms.FC.T4.E_46
import FiveAxioms.FC.T4.E_47
import FiveAxioms.FC.T4.E_48
import FiveAxioms.FC.T4.E_49
import FiveAxioms.FC.T4.E_5
import FiveAxioms.FC.T4.E_50
import FiveAxioms.FC.T4.E_51
import FiveAxioms.FC.T4.E_52
import FiveAxioms.FC.T4.E_53
import FiveAxioms.FC.T4.E_54
import FiveAxioms.FC.T4.E_55
import FiveAxioms.FC.T4.E_56
import FiveAxioms.FC.T4.E_57
import FiveAxioms.FC.T4.E_58
import FiveAxioms.FC.T4.E_59
import FiveAxioms.FC.T4.E_6
import FiveAxioms.FC.T4.E_60
import FiveAxioms.FC.T4.E_61
import FiveAxioms.FC.T4.E_62
import FiveAxioms.FC.T4.E_63
import FiveAxioms.FC.T4.E_64
import FiveAxioms.FC.T4.E_65
import FiveAxioms.FC.T4.E_66
import FiveAxioms.FC.T4.E_67
import FiveAxioms.FC.T4.E_68
import FiveAxioms.FC.T4.E_69
import FiveAxioms.FC.T4.E_7
import FiveAxioms.FC.T4.E_70
import FiveAxioms.FC.T4.E_71
import FiveAxioms.FC.T4.E_72
import FiveAxioms.FC.T4.E_73
import FiveAxioms.FC.T4.E_74
import FiveAxioms.FC.T4.E_75
import FiveAxioms.FC.T4.E_76
import FiveAxioms.FC.T4.E_77
import FiveAxioms.FC.T4.E_78
import FiveAxioms.FC.T4.E_79
import FiveAxioms.FC.T4.E_8
import FiveAxioms.FC.T4.E_80
import FiveAxioms.FC.T4.E_81
import FiveAxioms.FC.T4.E_82
import FiveAxioms.FC.T4.E_83
import FiveAxioms.FC.T4.E_84
import FiveAxioms.FC.T4.E_85
import FiveAxioms.FC.T4.E_86
import FiveAxioms.FC.T4.E_87
import FiveAxioms.FC.T4.E_88
import FiveAxioms.FC.T4.E_89
import FiveAxioms.FC.T4.E_9
import FiveAxioms.FC.T4.E_90
import FiveAxioms.FC.T4.E_91
import FiveAxioms.FC.T4.E_92
import FiveAxioms.FC.T4.E_93
import FiveAxioms.FC.T4.E_94
import FiveAxioms.FC.T4.E_95
import FiveAxioms.FC.T4.E_96
import FiveAxioms.FC.T4.E_97
import FiveAxioms.FC.T4.E_98
import FiveAxioms.FC.T4.E_99
import FiveAxioms.FC.T4.E_D
import FiveAxioms.FC.T4.Frames
import FiveAxioms.FC.T4.HTab
import FiveAxioms.FC.T4.H_Fq
import FiveAxioms.FC.T4.H_Fq_0
import FiveAxioms.FC.T4.H_Fq_1
import FiveAxioms.FC.T4.H_Fq_2
import FiveAxioms.FC.T4.H_Fq_3
import FiveAxioms.FC.T4.H_Fq_D
import FiveAxioms.FC.T4.H_Fr
import FiveAxioms.FC.T4.H_Fr_0
import FiveAxioms.FC.T4.H_Fr_1
import FiveAxioms.FC.T4.H_Fr_2
import FiveAxioms.FC.T4.H_Fr_3
import FiveAxioms.FC.T4.H_Fr_D
import FiveAxioms.FC.T4.H_al
import FiveAxioms.FC.T4.H_al_0
import FiveAxioms.FC.T4.H_al_1
import FiveAxioms.FC.T4.H_al_2
import FiveAxioms.FC.T4.H_al_3
import FiveAxioms.FC.T4.H_al_D
import FiveAxioms.FC.T4.H_be
import FiveAxioms.FC.T4.H_be_0
import FiveAxioms.FC.T4.H_be_1
import FiveAxioms.FC.T4.H_be_2
import FiveAxioms.FC.T4.H_be_3
import FiveAxioms.FC.T4.H_be_D
import FiveAxioms.FC.T4.H_pV
import FiveAxioms.FC.T4.H_pV_0
import FiveAxioms.FC.T4.H_pV_1
import FiveAxioms.FC.T4.H_pV_2
import FiveAxioms.FC.T4.H_pV_3
import FiveAxioms.FC.T4.H_pV_D
import FiveAxioms.FC.T4.H_qy
import FiveAxioms.FC.T4.H_qy_0
import FiveAxioms.FC.T4.H_qy_1
import FiveAxioms.FC.T4.H_qy_2
import FiveAxioms.FC.T4.H_qy_3
import FiveAxioms.FC.T4.H_qy_D
import FiveAxioms.FC.T4.NX_0
import FiveAxioms.FC.T4.NX_1
import FiveAxioms.FC.T4.NX_10
import FiveAxioms.FC.T4.NX_11
import FiveAxioms.FC.T4.NX_12
import FiveAxioms.FC.T4.NX_13
import FiveAxioms.FC.T4.NX_14
import FiveAxioms.FC.T4.NX_15
import FiveAxioms.FC.T4.NX_2
import FiveAxioms.FC.T4.NX_3
import FiveAxioms.FC.T4.NX_4
import FiveAxioms.FC.T4.NX_5
import FiveAxioms.FC.T4.NX_6
import FiveAxioms.FC.T4.NX_7
import FiveAxioms.FC.T4.NX_8
import FiveAxioms.FC.T4.NX_9
import FiveAxioms.FC.T4.NX_D
import FiveAxioms.FC.T4.RFrames
import FiveAxioms.FC.T4.RTab
import FiveAxioms.FC.T4.R_0
import FiveAxioms.FC.T4.R_1
import FiveAxioms.FC.T4.R_10
import FiveAxioms.FC.T4.R_11
import FiveAxioms.FC.T4.R_12
import FiveAxioms.FC.T4.R_13
import FiveAxioms.FC.T4.R_14
import FiveAxioms.FC.T4.R_15
import FiveAxioms.FC.T4.R_16
import FiveAxioms.FC.T4.R_17
import FiveAxioms.FC.T4.R_18
import FiveAxioms.FC.T4.R_19
import FiveAxioms.FC.T4.R_2
import FiveAxioms.FC.T4.R_20
import FiveAxioms.FC.T4.R_21
import FiveAxioms.FC.T4.R_22
import FiveAxioms.FC.T4.R_23
import FiveAxioms.FC.T4.R_24
import FiveAxioms.FC.T4.R_25
import FiveAxioms.FC.T4.R_26
import FiveAxioms.FC.T4.R_27
import FiveAxioms.FC.T4.R_28
import FiveAxioms.FC.T4.R_29
import FiveAxioms.FC.T4.R_3
import FiveAxioms.FC.T4.R_30
import FiveAxioms.FC.T4.R_31
import FiveAxioms.FC.T4.R_32
import FiveAxioms.FC.T4.R_33
import FiveAxioms.FC.T4.R_34
import FiveAxioms.FC.T4.R_35
import FiveAxioms.FC.T4.R_36
import FiveAxioms.FC.T4.R_37
import FiveAxioms.FC.T4.R_38
import FiveAxioms.FC.T4.R_39
import FiveAxioms.FC.T4.R_4
import FiveAxioms.FC.T4.R_40
import FiveAxioms.FC.T4.R_41
import FiveAxioms.FC.T4.R_42
import FiveAxioms.FC.T4.R_43
import FiveAxioms.FC.T4.R_44
import FiveAxioms.FC.T4.R_45
import FiveAxioms.FC.T4.R_46
import FiveAxioms.FC.T4.R_47
import FiveAxioms.FC.T4.R_48
import FiveAxioms.FC.T4.R_49
import FiveAxioms.FC.T4.R_5
import FiveAxioms.FC.T4.R_50
import FiveAxioms.FC.T4.R_51
import FiveAxioms.FC.T4.R_52
import FiveAxioms.FC.T4.R_53
import FiveAxioms.FC.T4.R_54
import FiveAxioms.FC.T4.R_55
import FiveAxioms.FC.T4.R_56
import FiveAxioms.FC.T4.R_57
import FiveAxioms.FC.T4.R_58
import FiveAxioms.FC.T4.R_59
import FiveAxioms.FC.T4.R_6
import FiveAxioms.FC.T4.R_60
import FiveAxioms.FC.T4.R_61
import FiveAxioms.FC.T4.R_62
import FiveAxioms.FC.T4.R_7
import FiveAxioms.FC.T4.R_8
import FiveAxioms.FC.T4.R_9
import FiveAxioms.FC.T4.R_D
import FiveAxioms.FC.T4.VFrames
import FiveAxioms.FC.T4.VTab
import FiveAxioms.FC.T4.V_Fq_0
import FiveAxioms.FC.T4.V_Fq_1
import FiveAxioms.FC.T4.V_Fq_2
import FiveAxioms.FC.T4.V_Fq_3
import FiveAxioms.FC.T4.V_Fq_D
import FiveAxioms.FC.T4.V_Fr_0
import FiveAxioms.FC.T4.V_Fr_1
import FiveAxioms.FC.T4.V_Fr_2
import FiveAxioms.FC.T4.V_Fr_3
import FiveAxioms.FC.T4.V_Fr_D
import FiveAxioms.FC.T4.V_al_0
import FiveAxioms.FC.T4.V_al_1
import FiveAxioms.FC.T4.V_al_2
import FiveAxioms.FC.T4.V_al_3
import FiveAxioms.FC.T4.V_al_D
import FiveAxioms.FC.T4.V_be_0
import FiveAxioms.FC.T4.V_be_1
import FiveAxioms.FC.T4.V_be_2
import FiveAxioms.FC.T4.V_be_3
import FiveAxioms.FC.T4.V_be_D
import FiveAxioms.FC.T4.V_pV_0
import FiveAxioms.FC.T4.V_pV_1
import FiveAxioms.FC.T4.V_pV_2
import FiveAxioms.FC.T4.V_pV_3
import FiveAxioms.FC.T4.V_pV_D
import FiveAxioms.FC.T4.V_qy_0
import FiveAxioms.FC.T4.V_qy_1
import FiveAxioms.FC.T4.V_qy_2
import FiveAxioms.FC.T4.V_qy_3
import FiveAxioms.FC.T4.V_qy_D
import FiveAxioms.FC.TabChk
import FiveAxioms.FC.VChk
import FiveAxioms.FC.VRow
import FiveAxioms.FC.VSem
import FiveAxioms.FC.W4
import FiveAxioms.FCDefs
import FiveAxioms.L2BDefs

/-! FC6 nEt2 table, seed 4: for every (a, b, i), |nEt2 − ‖g2 ⊙ Wk2 (Q2 − q_tok − q_pos − Er)‖| is within the frozen radius
(Er with the stored projection V4). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T4
open FiveAxioms FiveAxioms.X FiveAxioms.FC.Tab

theorem MT_len : MT.length = 64 := by decide +kernel
theorem MT_col : ∀ k : Fin 64, (MT.getD k.val []).length = 64 := by decide +kernel
theorem G2_len : FiveAxioms.FC.W.S4_g2.length = 64 := by decide +kernel
theorem WQ_len : FiveAxioms.FC.W.S4_Wq2.length = 64 := by decide +kernel
theorem WQ_row : ∀ e : Fin 64, (FiveAxioms.FC.W.S4_Wq2.getD e.val []).length = 64 := by decide +kernel
theorem WK_row : ∀ e : Fin 64, (FiveAxioms.FC.W.S4_Wk2.getD e.val []).length = 64 := by decide +kernel
theorem VP_len : FiveAxioms.FC.W.S4_Vp.length = 64 := by decide +kernel
theorem VP_row : ∀ e : Fin 64, (FiveAxioms.FC.W.S4_Vp.getD e.val []).length = 16 := by decide +kernel
theorem MT_ok (k : ℕ) (hk : k < 64) : chkMTc FiveAxioms.FC.W.S4_g2 FiveAxioms.FC.W.S4_Wq2 FiveAxioms.FC.W.S4_Wk2 FiveAxioms.FC.W.S4_Vp 124 253 80 MT k = true := by
  interval_cases k
  exacts [EM_0.ok0, EM_0.ok1, EM_0.ok2, EM_0.ok3, EM_0.ok4, EM_0.ok5, EM_0.ok6, EM_0.ok7, EM_1.ok8, EM_1.ok9, EM_1.ok10, EM_1.ok11, EM_1.ok12, EM_1.ok13, EM_1.ok14, EM_1.ok15, EM_2.ok16, EM_2.ok17, EM_2.ok18, EM_2.ok19, EM_2.ok20, EM_2.ok21, EM_2.ok22, EM_2.ok23, EM_3.ok24, EM_3.ok25, EM_3.ok26, EM_3.ok27, EM_3.ok28, EM_3.ok29, EM_3.ok30, EM_3.ok31, EM_4.ok32, EM_4.ok33, EM_4.ok34, EM_4.ok35, EM_4.ok36, EM_4.ok37, EM_4.ok38, EM_4.ok39, EM_5.ok40, EM_5.ok41, EM_5.ok42, EM_5.ok43, EM_5.ok44, EM_5.ok45, EM_5.ok46, EM_5.ok47, EM_6.ok48, EM_6.ok49, EM_6.ok50, EM_6.ok51, EM_6.ok52, EM_6.ok53, EM_6.ok54, EM_6.ok55, EM_7.ok56, EM_7.ok57, EM_7.ok58, EM_7.ok59, EM_7.ok60, EM_7.ok61, EM_7.ok62, EM_7.ok63]
/-- the stored `M~` columns are within 2^-81 of `Mr` (θ, V4). -/
theorem MT_close (c e : Fin 64) : |lR (MT.getD c.val []) 80 e - Mr W.θ4.toL2W W.V4 e c| ≤ 1 / 2 ^ 81 := by
  rw [← mtCol_real W.θ4.toL2W W.V4 FiveAxioms.FC.W.S4_g2 FiveAxioms.FC.W.S4_Wq2 FiveAxioms.FC.W.S4_Wk2 FiveAxioms.FC.W.S4_Vp 26 38 36 62 124 253 G2_len WQ_len WQ_row WK_row VP_len VP_row
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (by norm_num) (by norm_num) c e]
  exact mt_close _ _ _ _ _ 124 253 c (MT_ok c.val c.isLt) e
theorem E_rows (n : ℕ) (hn : n < AR.length) :
    ∃ hP : n < EP.length, (match ((AR[n]'hn), EP[n]) with
      | (abj, p) => chkSig 36 128 (cent64 (e0 abj.1 (abj.2.2 - 1))) (SIG.getD (abj.1 * 63 + (abj.2.2 - 1)) (0, 0)).1
          (SIG.getD (abj.1 * 63 + (abj.2.2 - 1)) (0, 0)).2 &&
        chkRCore 128 151 111 80 65 62 110 R_RS R_RN E_RY MT (SIG.getD (abj.1 * 63 + (abj.2.2 - 1)) (0, 0)).1
          (SIG.getD (abj.1 * 63 + (abj.2.2 - 1)) (0, 0)).2 (mkX0 69 0 CC (e0 abj.2.1 abj.2.2))
          (unpk NX_WB NX_OFF 64 (NX.getD (abj.1 * 63 + (abj.2.2 - 1)) 0))
          ((unpk E_WB E_OFF 71 p).getD 0 0) ((unpk E_WB E_OFF 71 p).getD 1 0) ((unpk E_WB E_OFF 71 p).getD 2 0)
          ((unpk E_WB E_OFF 71 p).getD 3 0) ((unpk E_WB E_OFF 71 p).getD 4 0) ((unpk E_WB E_OFF 71 p).getD 5 0)
          ((unpk E_WB E_OFF 71 p).getD 6 0) ((unpk E_WB E_OFF 71 p).drop 7)) = true :=
  zipAll_chunk _ AR EP 8 504 (by simp [AR]) (by
    intro c hc
    interval_cases c
    exacts [E_0.ok0, E_0.ok1, E_0.ok2, E_0.ok3, E_1.ok4, E_1.ok5, E_1.ok6, E_1.ok7, E_2.ok8, E_2.ok9, E_2.ok10, E_2.ok11, E_3.ok12, E_3.ok13, E_3.ok14, E_3.ok15, E_4.ok16, E_4.ok17, E_4.ok18, E_4.ok19, E_5.ok20, E_5.ok21, E_5.ok22, E_5.ok23, E_6.ok24, E_6.ok25, E_6.ok26, E_6.ok27, E_7.ok28, E_7.ok29, E_7.ok30, E_7.ok31, E_8.ok32, E_8.ok33, E_8.ok34, E_8.ok35, E_9.ok36, E_9.ok37, E_9.ok38, E_9.ok39, E_10.ok40, E_10.ok41, E_10.ok42, E_10.ok43, E_11.ok44, E_11.ok45, E_11.ok46, E_11.ok47, E_12.ok48, E_12.ok49, E_12.ok50, E_12.ok51, E_13.ok52, E_13.ok53, E_13.ok54, E_13.ok55, E_14.ok56, E_14.ok57, E_14.ok58, E_14.ok59, E_15.ok60, E_15.ok61, E_15.ok62, E_15.ok63, E_16.ok64, E_16.ok65, E_16.ok66, E_16.ok67, E_17.ok68, E_17.ok69, E_17.ok70, E_17.ok71, E_18.ok72, E_18.ok73, E_18.ok74, E_18.ok75, E_19.ok76, E_19.ok77, E_19.ok78, E_19.ok79, E_20.ok80, E_20.ok81, E_20.ok82, E_20.ok83, E_21.ok84, E_21.ok85, E_21.ok86, E_21.ok87, E_22.ok88, E_22.ok89, E_22.ok90, E_22.ok91, E_23.ok92, E_23.ok93, E_23.ok94, E_23.ok95, E_24.ok96, E_24.ok97, E_24.ok98, E_24.ok99, E_25.ok100, E_25.ok101, E_25.ok102, E_25.ok103, E_26.ok104, E_26.ok105, E_26.ok106, E_26.ok107, E_27.ok108, E_27.ok109, E_27.ok110, E_27.ok111, E_28.ok112, E_28.ok113, E_28.ok114, E_28.ok115, E_29.ok116, E_29.ok117, E_29.ok118, E_29.ok119, E_30.ok120, E_30.ok121, E_30.ok122, E_30.ok123, E_31.ok124, E_31.ok125, E_31.ok126, E_31.ok127, E_32.ok128, E_32.ok129, E_32.ok130, E_32.ok131, E_33.ok132, E_33.ok133, E_33.ok134, E_33.ok135, E_34.ok136, E_34.ok137, E_34.ok138, E_34.ok139, E_35.ok140, E_35.ok141, E_35.ok142, E_35.ok143, E_36.ok144, E_36.ok145, E_36.ok146, E_36.ok147, E_37.ok148, E_37.ok149, E_37.ok150, E_37.ok151, E_38.ok152, E_38.ok153, E_38.ok154, E_38.ok155, E_39.ok156, E_39.ok157, E_39.ok158, E_39.ok159, E_40.ok160, E_40.ok161, E_40.ok162, E_40.ok163, E_41.ok164, E_41.ok165, E_41.ok166, E_41.ok167, E_42.ok168, E_42.ok169, E_42.ok170, E_42.ok171, E_43.ok172, E_43.ok173, E_43.ok174, E_43.ok175, E_44.ok176, E_44.ok177, E_44.ok178, E_44.ok179, E_45.ok180, E_45.ok181, E_45.ok182, E_45.ok183, E_46.ok184, E_46.ok185, E_46.ok186, E_46.ok187, E_47.ok188, E_47.ok189, E_47.ok190, E_47.ok191, E_48.ok192, E_48.ok193, E_48.ok194, E_48.ok195, E_49.ok196, E_49.ok197, E_49.ok198, E_49.ok199, E_50.ok200, E_50.ok201, E_50.ok202, E_50.ok203, E_51.ok204, E_51.ok205, E_51.ok206, E_51.ok207, E_52.ok208, E_52.ok209, E_52.ok210, E_52.ok211, E_53.ok212, E_53.ok213, E_53.ok214, E_53.ok215, E_54.ok216, E_54.ok217, E_54.ok218, E_54.ok219, E_55.ok220, E_55.ok221, E_55.ok222, E_55.ok223, E_56.ok224, E_56.ok225, E_56.ok226, E_56.ok227, E_57.ok228, E_57.ok229, E_57.ok230, E_57.ok231, E_58.ok232, E_58.ok233, E_58.ok234, E_58.ok235, E_59.ok236, E_59.ok237, E_59.ok238, E_59.ok239, E_60.ok240, E_60.ok241, E_60.ok242, E_60.ok243, E_61.ok244, E_61.ok245, E_61.ok246, E_61.ok247, E_62.ok248, E_62.ok249, E_62.ok250, E_62.ok251, E_63.ok252, E_63.ok253, E_63.ok254, E_63.ok255, E_64.ok256, E_64.ok257, E_64.ok258, E_64.ok259, E_65.ok260, E_65.ok261, E_65.ok262, E_65.ok263, E_66.ok264, E_66.ok265, E_66.ok266, E_66.ok267, E_67.ok268, E_67.ok269, E_67.ok270, E_67.ok271, E_68.ok272, E_68.ok273, E_68.ok274, E_68.ok275, E_69.ok276, E_69.ok277, E_69.ok278, E_69.ok279, E_70.ok280, E_70.ok281, E_70.ok282, E_70.ok283, E_71.ok284, E_71.ok285, E_71.ok286, E_71.ok287, E_72.ok288, E_72.ok289, E_72.ok290, E_72.ok291, E_73.ok292, E_73.ok293, E_73.ok294, E_73.ok295, E_74.ok296, E_74.ok297, E_74.ok298, E_74.ok299, E_75.ok300, E_75.ok301, E_75.ok302, E_75.ok303, E_76.ok304, E_76.ok305, E_76.ok306, E_76.ok307, E_77.ok308, E_77.ok309, E_77.ok310, E_77.ok311, E_78.ok312, E_78.ok313, E_78.ok314, E_78.ok315, E_79.ok316, E_79.ok317, E_79.ok318, E_79.ok319, E_80.ok320, E_80.ok321, E_80.ok322, E_80.ok323, E_81.ok324, E_81.ok325, E_81.ok326, E_81.ok327, E_82.ok328, E_82.ok329, E_82.ok330, E_82.ok331, E_83.ok332, E_83.ok333, E_83.ok334, E_83.ok335, E_84.ok336, E_84.ok337, E_84.ok338, E_84.ok339, E_85.ok340, E_85.ok341, E_85.ok342, E_85.ok343, E_86.ok344, E_86.ok345, E_86.ok346, E_86.ok347, E_87.ok348, E_87.ok349, E_87.ok350, E_87.ok351, E_88.ok352, E_88.ok353, E_88.ok354, E_88.ok355, E_89.ok356, E_89.ok357, E_89.ok358, E_89.ok359, E_90.ok360, E_90.ok361, E_90.ok362, E_90.ok363, E_91.ok364, E_91.ok365, E_91.ok366, E_91.ok367, E_92.ok368, E_92.ok369, E_92.ok370, E_92.ok371, E_93.ok372, E_93.ok373, E_93.ok374, E_93.ok375, E_94.ok376, E_94.ok377, E_94.ok378, E_94.ok379, E_95.ok380, E_95.ok381, E_95.ok382, E_95.ok383, E_96.ok384, E_96.ok385, E_96.ok386, E_96.ok387, E_97.ok388, E_97.ok389, E_97.ok390, E_97.ok391, E_98.ok392, E_98.ok393, E_98.ok394, E_98.ok395, E_99.ok396, E_99.ok397, E_99.ok398, E_99.ok399, E_100.ok400, E_100.ok401, E_100.ok402, E_100.ok403, E_101.ok404, E_101.ok405, E_101.ok406, E_101.ok407, E_102.ok408, E_102.ok409, E_102.ok410, E_102.ok411, E_103.ok412, E_103.ok413, E_103.ok414, E_103.ok415, E_104.ok416, E_104.ok417, E_104.ok418, E_104.ok419, E_105.ok420, E_105.ok421, E_105.ok422, E_105.ok423, E_106.ok424, E_106.ok425, E_106.ok426, E_106.ok427, E_107.ok428, E_107.ok429, E_107.ok430, E_107.ok431, E_108.ok432, E_108.ok433, E_108.ok434, E_108.ok435, E_109.ok436, E_109.ok437, E_109.ok438, E_109.ok439, E_110.ok440, E_110.ok441, E_110.ok442, E_110.ok443, E_111.ok444, E_111.ok445, E_111.ok446, E_111.ok447, E_112.ok448, E_112.ok449, E_112.ok450, E_112.ok451, E_113.ok452, E_113.ok453, E_113.ok454, E_113.ok455, E_114.ok456, E_114.ok457, E_114.ok458, E_114.ok459, E_115.ok460, E_115.ok461, E_115.ok462, E_115.ok463, E_116.ok464, E_116.ok465, E_116.ok466, E_116.ok467, E_117.ok468, E_117.ok469, E_117.ok470, E_117.ok471, E_118.ok472, E_118.ok473, E_118.ok474, E_118.ok475, E_119.ok476, E_119.ok477, E_119.ok478, E_119.ok479, E_120.ok480, E_120.ok481, E_120.ok482, E_120.ok483, E_121.ok484, E_121.ok485, E_121.ok486, E_121.ok487, E_122.ok488, E_122.ok489, E_122.ok490, E_122.ok491, E_123.ok492, E_123.ok493, E_123.ok494, E_123.ok495, E_124.ok496, E_124.ok497, E_124.ok498, E_124.ok499, E_125.ok500, E_125.ok501, E_125.ok502, E_125.ok503]) n hn
theorem EZ_rows (n : ℕ) (hn : n < AR.length) :
    ∃ hP : n < E2P.length, (match ((AR[n]'hn), E2P[n]) with
      | (abi, p) => chkE2 128 110 78 E_RE E_RY Sb Si Sa (yE E_WB E_OFF EP (504 * abi.1 + 63 * abi.2.1 + abi.2.2)) abi.2.1 abi.2.2
          ((unpk E2_WB E2_OFF 3 p).getD 0 0) ((unpk E2_WB E2_OFF 3 p).getD 1 0) ((unpk E2_WB E2_OFF 3 p).getD 2 0)) = true :=
  zipAll_chunk _ AR E2P 32 126 (by simp [AR]) (by
    intro c hc
    interval_cases c
    exacts [EZ_0.ok0, EZ_0.ok1, EZ_0.ok2, EZ_0.ok3, EZ_1.ok4, EZ_1.ok5, EZ_1.ok6, EZ_1.ok7, EZ_2.ok8, EZ_2.ok9, EZ_2.ok10, EZ_2.ok11, EZ_3.ok12, EZ_3.ok13, EZ_3.ok14, EZ_3.ok15, EZ_4.ok16, EZ_4.ok17, EZ_4.ok18, EZ_4.ok19, EZ_5.ok20, EZ_5.ok21, EZ_5.ok22, EZ_5.ok23, EZ_6.ok24, EZ_6.ok25, EZ_6.ok26, EZ_6.ok27, EZ_7.ok28, EZ_7.ok29, EZ_7.ok30, EZ_7.ok31, EZ_8.ok32, EZ_8.ok33, EZ_8.ok34, EZ_8.ok35, EZ_9.ok36, EZ_9.ok37, EZ_9.ok38, EZ_9.ok39, EZ_10.ok40, EZ_10.ok41, EZ_10.ok42, EZ_10.ok43, EZ_11.ok44, EZ_11.ok45, EZ_11.ok46, EZ_11.ok47, EZ_12.ok48, EZ_12.ok49, EZ_12.ok50, EZ_12.ok51, EZ_13.ok52, EZ_13.ok53, EZ_13.ok54, EZ_13.ok55, EZ_14.ok56, EZ_14.ok57, EZ_14.ok58, EZ_14.ok59, EZ_15.ok60, EZ_15.ok61, EZ_15.ok62, EZ_15.ok63, EZ_16.ok64, EZ_16.ok65, EZ_16.ok66, EZ_16.ok67, EZ_17.ok68, EZ_17.ok69, EZ_17.ok70, EZ_17.ok71, EZ_18.ok72, EZ_18.ok73, EZ_18.ok74, EZ_18.ok75, EZ_19.ok76, EZ_19.ok77, EZ_19.ok78, EZ_19.ok79, EZ_20.ok80, EZ_20.ok81, EZ_20.ok82, EZ_20.ok83, EZ_21.ok84, EZ_21.ok85, EZ_21.ok86, EZ_21.ok87, EZ_22.ok88, EZ_22.ok89, EZ_22.ok90, EZ_22.ok91, EZ_23.ok92, EZ_23.ok93, EZ_23.ok94, EZ_23.ok95, EZ_24.ok96, EZ_24.ok97, EZ_24.ok98, EZ_24.ok99, EZ_25.ok100, EZ_25.ok101, EZ_25.ok102, EZ_25.ok103, EZ_26.ok104, EZ_26.ok105, EZ_26.ok106, EZ_26.ok107, EZ_27.ok108, EZ_27.ok109, EZ_27.ok110, EZ_27.ok111, EZ_28.ok112, EZ_28.ok113, EZ_28.ok114, EZ_28.ok115, EZ_29.ok116, EZ_29.ok117, EZ_29.ok118, EZ_29.ok119, EZ_30.ok120, EZ_30.ok121, EZ_30.ok122, EZ_30.ok123, EZ_31.ok124, EZ_31.ok125]) n hn
theorem AR_get (a b : Fin 8) (i : Fin 63) (hn : 504 * a.val + 63 * b.val + i.val < AR.length) :
    (AR[504 * a.val + 63 * b.val + i.val]'hn) = (a.val, b.val, i.val) := by
  simp only [AR, List.getElem_map, List.getElem_range]
  rw [show (504 * a.val + 63 * b.val + i.val) / 504 = a.val by omega, show (504 * a.val + 63 * b.val + i.val) / 63 % 8 = b.val by omega,
    show (504 * a.val + 63 * b.val + i.val) % 63 = i.val by omega]
/-- the certified `y = ln0(R1) · M~` records, against `Mr`. -/
theorem E_y (a b : Fin 8) (i : Fin 63) (c : Fin 64) :
    |((yE E_WB E_OFF EP (504 * a.val + 63 * b.val + i.val)).getD c.val 0 : ℝ) / 2 ^ 110 - mcol W.θ4.toL2W W.V4 a b i c| ≤
      (E_RY : ℝ) / 2 ^ 110 + 1 / 2 ^ 75 := by
  apply y_mcol W.θ4.toL2W W.V4 MT c (MT_close c) a b i
  set n := 504 * a.val + 63 * b.val + i.val with hn_def
  have hn : n < AR.length := by simp only [AR, List.length_map, List.length_range]; omega
  obtain ⟨hP, h⟩ := E_rows n hn
  rw [AR_get a b i hn] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hsig, hcore⟩ := h
  set i' : Fin 63 := ⟨i.val - 1, by omega⟩ with hi_def
  set m := a.val * 63 + (i.val - 1) with hm_def
  have hm : m < AT.length := by simp only [AT, List.length_map, List.length_range]; omega
  obtain ⟨hNP, hNX⟩ := NX_rows m hm
  have hAT : (AT[m]'hm) = (a.val, i.val - 1) := by
    simp only [AT, List.getElem_map, List.getElem_range]
    rw [show m / 63 = a.val by omega, show m % 63 = i.val - 1 by omega]
  rw [hAT] at hNX
  rw [getD_eq NX 0 m hNP] at hcore
  obtain ⟨-, -, t3⟩ := rrow_sound (e0 a.val (i.val - 1)) (e0 b.val i.val) G1 B1 CC _ WV1 WO1 WV1T WO1T MT
    36 28 30 37 38 128 151 111 80 65 62 110 69 0 R_RS R_RN E_RY _ _ _ _ _ _ _ _ _ _
    (e0_len a i') (e0_len b i) G1_len B1_len WV1_len WO1_len WV1T_eq WO1T_eq CC_ok
    (by rw [hNX]) (by norm_num) (by norm_num) (by norm_num) hsig hcore
    _ _ (e0_lR a i') (e0_lR b i) _ _ g_lR b_lR _ _ Wv_eq Wo_eq
  have hk : c.val < MT.length := by rw [MT_len]; exact c.isLt
  have hk' : c.val < ((unpk E_WB E_OFF 71 (EP[n]'hP)).drop 7).length := by simp only [List.length_drop, unpk_length]; omega
  have hlen : (MT[c.val]'hk).length = 64 := by rw [← getD_eq MT [] c.val hk]; exact MT_col c
  have t := t3 c.val hk hk' hlen
  have e1 : ∀ h, ((unpk E_WB E_OFF 71 (EP[n]'hP)).drop 7)[c.val]'h = (yE E_WB E_OFF EP n).getD c.val 0 := by
    intro h; rw [yE, getD_eq EP 0 n hP, getD_eq _ 0 c.val (by simp only [List.length_drop, unpk_length]; omega)]
  have e2 : ∀ e : Fin 64, lR (MT[c.val]'hk) 80 e = lR (MT.getD c.val []) 80 e := fun e => by rw [getD_eq MT [] c.val hk]
  rw [e1] at t; simp only [e2] at t; exact t
/-- **nEt2 certified** (frozen radius 7.292e-14): for every (a, b, i),
`|nEt2(a, b, i) − ‖g2 ⊙ Wk2 (Q2 − q_tok − q_pos − Er)(a, b, i)‖| ≤ E_RE / 2^78`, Er with V4. -/
theorem E_sound (a b : Fin 8) (i : Fin 63) :
    |((unpk E2_WB E2_OFF 3 (E2P.getD (504 * a.val + 63 * b.val + i.val) 0)).getD 2 0 : ℝ) / 2 ^ 78 - X.nrm (vEt W.θ4.toL2W W.V4 a b i)| ≤
      (E_RE : ℝ) / 2 ^ 78 := by
  refine etab_generic W.θ4.toL2W W.V4 EP E2P E_WB E2_WB E_OFF E2_OFF Sab Sb Si Sa 128 110 78 E_RE E_RY E_y ?_ ?_ ?_ ES_0.sa ?_ a b i
  · intro a b
    have ha := a.isLt; have hb := b.isLt
    obtain ⟨a, _⟩ := a; obtain ⟨b, _⟩ := b
    simp only at ha hb ⊢
    interval_cases a <;> interval_cases b
    exacts [ESab_0.ab0, ESab_0.ab1, ESab_0.ab2, ESab_0.ab3, ESab_0.ab4, ESab_0.ab5, ESab_0.ab6, ESab_0.ab7, ESab_1.ab0, ESab_1.ab1, ESab_1.ab2, ESab_1.ab3, ESab_1.ab4, ESab_1.ab5, ESab_1.ab6, ESab_1.ab7, ESab_2.ab0, ESab_2.ab1, ESab_2.ab2, ESab_2.ab3, ESab_2.ab4, ESab_2.ab5, ESab_2.ab6, ESab_2.ab7, ESab_3.ab0, ESab_3.ab1, ESab_3.ab2, ESab_3.ab3, ESab_3.ab4, ESab_3.ab5, ESab_3.ab6, ESab_3.ab7, ESab_4.ab0, ESab_4.ab1, ESab_4.ab2, ESab_4.ab3, ESab_4.ab4, ESab_4.ab5, ESab_4.ab6, ESab_4.ab7, ESab_5.ab0, ESab_5.ab1, ESab_5.ab2, ESab_5.ab3, ESab_5.ab4, ESab_5.ab5, ESab_5.ab6, ESab_5.ab7, ESab_6.ab0, ESab_6.ab1, ESab_6.ab2, ESab_6.ab3, ESab_6.ab4, ESab_6.ab5, ESab_6.ab6, ESab_6.ab7, ESab_7.ab0, ESab_7.ab1, ESab_7.ab2, ESab_7.ab3, ESab_7.ab4, ESab_7.ab5, ESab_7.ab6, ESab_7.ab7]
  · intro b
    have hb := b.isLt; obtain ⟨b, _⟩ := b; simp only at hb ⊢
    interval_cases b
    exacts [ES_0.b0, ES_0.b1, ES_0.b2, ES_0.b3, ES_0.b4, ES_0.b5, ES_0.b6, ES_0.b7]
  · intro i
    have hi := i.isLt; obtain ⟨i, _⟩ := i; simp only at hi ⊢
    interval_cases i
    exacts [ES_1.i0, ES_1.i1, ES_1.i2, ES_1.i3, ES_1.i4, ES_1.i5, ES_1.i6, ES_1.i7, ES_2.i8, ES_2.i9, ES_2.i10, ES_2.i11, ES_2.i12, ES_2.i13, ES_2.i14, ES_2.i15, ES_3.i16, ES_3.i17, ES_3.i18, ES_3.i19, ES_3.i20, ES_3.i21, ES_3.i22, ES_3.i23, ES_4.i24, ES_4.i25, ES_4.i26, ES_4.i27, ES_4.i28, ES_4.i29, ES_4.i30, ES_4.i31, ES_5.i32, ES_5.i33, ES_5.i34, ES_5.i35, ES_5.i36, ES_5.i37, ES_5.i38, ES_5.i39, ES_6.i40, ES_6.i41, ES_6.i42, ES_6.i43, ES_6.i44, ES_6.i45, ES_6.i46, ES_6.i47, ES_7.i48, ES_7.i49, ES_7.i50, ES_7.i51, ES_7.i52, ES_7.i53, ES_7.i54, ES_7.i55, ES_8.i56, ES_8.i57, ES_8.i58, ES_8.i59, ES_8.i60, ES_8.i61, ES_8.i62]
  · intro a b i
    have hn : 504 * a.val + 63 * b.val + i.val < AR.length := by simp only [AR, List.length_map, List.length_range]; omega
    obtain ⟨hP, h⟩ := EZ_rows _ hn
    rw [AR_get a b i hn] at h
    rw [getD_eq E2P 0 _ hP]; exact h

end FiveAxioms.FC.T4
