import FiveAxioms.FC.VRow
import FiveAxioms.FC.T2.HTab
import FiveAxioms.FC.T2.V_al_0
import FiveAxioms.FC.T2.V_al_1
import FiveAxioms.FC.T2.V_al_2
import FiveAxioms.FC.T2.V_al_3
import FiveAxioms.FC.T2.V_be_0
import FiveAxioms.FC.T2.V_be_1
import FiveAxioms.FC.T2.V_be_2
import FiveAxioms.FC.T2.V_be_3
import FiveAxioms.FC.T2.V_pV_0
import FiveAxioms.FC.T2.V_pV_1
import FiveAxioms.FC.T2.V_pV_2
import FiveAxioms.FC.T2.V_pV_3
import FiveAxioms.FC.T2.V_qy_0
import FiveAxioms.FC.T2.V_qy_1
import FiveAxioms.FC.T2.V_qy_2
import FiveAxioms.FC.T2.V_qy_3
import FiveAxioms.FC.T2.V_Fq_0
import FiveAxioms.FC.T2.V_Fq_1
import FiveAxioms.FC.T2.V_Fq_2
import FiveAxioms.FC.T2.V_Fq_3
import FiveAxioms.FC.T2.V_Fr_0
import FiveAxioms.FC.T2.V_Fr_1
import FiveAxioms.FC.T2.V_Fr_2
import FiveAxioms.FC.T2.V_Fr_3

/-! FC6 V tables, seed 2: |V_f(x, j)_k − cent(v1_θ(x, j)) · F_f[:, k]| ≤ r_f for every token, position and column,
v1 = LN1(e0) Wv Wo the layer-1 value output (`L2W.v1`). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T2
open FiveAxioms FiveAxioms.X FiveAxioms.FC.Tab

theorem WV1_eq : WV1 = W.S2_Wv := by decide +kernel
theorem WO1_eq : WO1 = W.S2_Wo := by decide +kernel
theorem G1_eq : G1 = FiveAxioms.A8.D2_gI := by decide +kernel
theorem B1_eq : B1 = FiveAxioms.A8.D2_bI := by decide +kernel
theorem WV1_len : WV1.length = 64 := by decide +kernel
theorem WO1_len : WO1.length = 64 := by decide +kernel
theorem WV1_row : ∀ a : Fin 64, (WV1.getD a.val []).length = 64 := by decide +kernel
theorem WO1_row : ∀ a : Fin 64, (WO1.getD a.val []).length = 64 := by decide +kernel
theorem G1_len : G1.length = 64 := by decide +kernel
theorem B1_len : B1.length = 64 := by decide +kernel
theorem e0_len (x : Fin 8) (j : Fin 63) : (e0 x.val j.val).length = 64 := by
  simp only [e0, List.length_zipWith, eI_len x, pI_len j]; rfl
theorem e0_lR (x : Fin 8) (j : Fin 63) (e : Fin 64) : W.θ2.toL2W.e0 x j e = lR (e0 x.val j.val) 35 e := by
  rw [e0_eq]
  have h1 : e.val < (FiveAxioms.A8.D2_eI.getD x.val []).length := by rw [eI_len x]; exact e.isLt
  have h2 : e.val < (FiveAxioms.A8.D2_pI.getD j.val []).length := by rw [pI_len j]; exact e.isLt
  have h3 : e.val < (e0 x.val j.val).length := by rw [e0_len x j]; exact e.isLt
  simp only [e0R, lR]; rw [getD_eq _ 0 e.val h3]
  simp only [e0, List.getElem_zipWith, getD_eq _ 0 e.val h1, getD_eq _ 0 e.val h2]
theorem g_lR (e : Fin 64) : (W.θ2.toL2W.toL1W.g e : ℝ) = lR G1 27 e := by
  rw [G1_eq]; simp only [lR, W.θ2, FiveAxioms.A8.D2, L1Data.θ]; push_cast; rfl
theorem b_lR (e : Fin 64) : (W.θ2.toL2W.toL1W.b e : ℝ) = lR B1 32 e := by
  rw [B1_eq]; simp only [lR, W.θ2, FiveAxioms.A8.D2, L1Data.θ]; push_cast; rfl
theorem Wv_eq : W.θ2.toL2W.Wv = mQ WV1 38 := by rw [WV1_eq]; rfl
theorem Wo_eq : W.θ2.toL2W.Wo = mQ WO1 38 := by rw [WO1_eq]; rfl

set_option exponentiation.threshold 1000 in
theorem V_al_KP_eq : V_al_KP = 2 ^ ((32 + (38 + (38 + (6 + 64)))) + (27 + (6 + 35) + (38 + (38 + (6 + 64))))) := by norm_num [V_al_KP]
set_option exponentiation.threshold 1000 in
theorem V_al_KC_eq : V_al_KC = 2 ^ (74 + (27 + (6 + 35) + (38 + (38 + (6 + 64))))) := by norm_num [V_al_KC]
set_option exponentiation.threshold 1000 in
theorem V_al_KN_eq : V_al_KN = 2 ^ (128 + 74 + (32 + (38 + (38 + (6 + 64))))) := by norm_num [V_al_KN]
theorem G_al_len : G_al.length = 16 := by decide +kernel
theorem VAL_col : ∀ k : Fin 16, (AL.getD k.val []).length = 64 := by decide +kernel
theorem G_al_ok : ∀ k : Fin 16, G_al.getD k.val [] = matvecL WV1 (matvecL WO1 (cent64 (AL.getD k.val []))) := by
  intro k; fin_cases k
  exacts [G_al_ok_0, G_al_ok_1, G_al_ok_2, G_al_ok_3, G_al_ok_4, G_al_ok_5, G_al_ok_6, G_al_ok_7, G_al_ok_8, G_al_ok_9, G_al_ok_10, G_al_ok_11, G_al_ok_12, G_al_ok_13, G_al_ok_14, G_al_ok_15]
theorem V_al_rows (n : ℕ) (hn : n < AT.length) :
    ∃ (_ : n < SIG.length) (hP : n < VP_al.length), chkSig 35 128 (cent64 (e0 AT[n].1 AT[n].2)) SIG[n].1 SIG[n].2 = true ∧
      chkVRow V_al_KP V_al_KC V_al_KN V_al_RADN G_al (hadL G1 (cent64 (e0 AT[n].1 AT[n].2))) B1 SIG[n].1 SIG[n].2
        (unpk V_al_WB V_al_OFF 16 VP_al[n]) = true :=
  chkVAtoms_all _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 32 16 (by simp [AT]) (by
    intro c hc
    interval_cases c
    exacts [V_al_0.ok0, V_al_0.ok1, V_al_0.ok2, V_al_0.ok3, V_al_1.ok4, V_al_1.ok5, V_al_1.ok6, V_al_1.ok7, V_al_2.ok8, V_al_2.ok9, V_al_2.ok10, V_al_2.ok11, V_al_3.ok12, V_al_3.ok13, V_al_3.ok14, V_al_3.ok15]) n hn
/-- **V_al certified** (radius 5.983e-16 ≤ RADN/2^(SB+aC+aN)). -/
theorem V_al_sound (x : Fin 8) (j : Fin 63) (k : Fin 16) :
    |tabR V_al_WB V_al_OFF 16 VP_al 74 (x.val * 63 + j.val) k.val -
        ∑ e : Fin 64, cent (W.θ2.toL2W.v1 x j) e * colR AL 64 k.val e| ≤
      (V_al_RADN : ℝ) / 2 ^ (74 + (32 + (38 + (38 + (6 + 64)))) + (27 + (6 + 35) + (38 + (38 + (6 + 64))))) := by
  have hn : x.val * 63 + j.val < AT.length := by simp only [AT, List.length_map, List.length_range]; omega
  obtain ⟨_, hP, hs, hr⟩ := V_al_rows _ hn
  simp only [AT, List.getElem_map, List.getElem_range] at hs hr
  rw [show (x.val * 63 + j.val) / 63 = x.val by omega, show (x.val * 63 + j.val) % 63 = j.val by omega] at hs hr
  rw [V_al_KP_eq, V_al_KC_eq, V_al_KN_eq] at hr
  exact vrow_sound (e0 x.val j.val) G1 B1 WV1 WO1 AL G_al 35 27 32 38 38 64 74 128 V_al_RADN _ _
    V_al_WB V_al_OFF 16 VP_al _ k.val (e0_len x j) G1_len B1_len WV1_len WV1_row WO1_len WO1_row
    (by rw [G_al_len]; exact k.isLt) (VAL_col k) (G_al_ok k) hP k.isLt hs hr
    _ (e0_lR x j) _ _ g_lR b_lR _ _ Wv_eq Wo_eq

set_option exponentiation.threshold 1000 in
theorem V_be_KP_eq : V_be_KP = 2 ^ ((32 + (38 + (38 + (6 + 67)))) + (27 + (6 + 35) + (38 + (38 + (6 + 67))))) := by norm_num [V_be_KP]
set_option exponentiation.threshold 1000 in
theorem V_be_KC_eq : V_be_KC = 2 ^ (71 + (27 + (6 + 35) + (38 + (38 + (6 + 67))))) := by norm_num [V_be_KC]
set_option exponentiation.threshold 1000 in
theorem V_be_KN_eq : V_be_KN = 2 ^ (128 + 71 + (32 + (38 + (38 + (6 + 67))))) := by norm_num [V_be_KN]
theorem G_be_len : G_be.length = 16 := by decide +kernel
theorem VBE_col : ∀ k : Fin 16, (BE.getD k.val []).length = 64 := by decide +kernel
theorem G_be_ok : ∀ k : Fin 16, G_be.getD k.val [] = matvecL WV1 (matvecL WO1 (cent64 (BE.getD k.val []))) := by
  intro k; fin_cases k
  exacts [G_be_ok_0, G_be_ok_1, G_be_ok_2, G_be_ok_3, G_be_ok_4, G_be_ok_5, G_be_ok_6, G_be_ok_7, G_be_ok_8, G_be_ok_9, G_be_ok_10, G_be_ok_11, G_be_ok_12, G_be_ok_13, G_be_ok_14, G_be_ok_15]
theorem V_be_rows (n : ℕ) (hn : n < AT.length) :
    ∃ (_ : n < SIG.length) (hP : n < VP_be.length), chkSig 35 128 (cent64 (e0 AT[n].1 AT[n].2)) SIG[n].1 SIG[n].2 = true ∧
      chkVRow V_be_KP V_be_KC V_be_KN V_be_RADN G_be (hadL G1 (cent64 (e0 AT[n].1 AT[n].2))) B1 SIG[n].1 SIG[n].2
        (unpk V_be_WB V_be_OFF 16 VP_be[n]) = true :=
  chkVAtoms_all _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 32 16 (by simp [AT]) (by
    intro c hc
    interval_cases c
    exacts [V_be_0.ok0, V_be_0.ok1, V_be_0.ok2, V_be_0.ok3, V_be_1.ok4, V_be_1.ok5, V_be_1.ok6, V_be_1.ok7, V_be_2.ok8, V_be_2.ok9, V_be_2.ok10, V_be_2.ok11, V_be_3.ok12, V_be_3.ok13, V_be_3.ok14, V_be_3.ok15]) n hn
/-- **V_be certified** (radius 6.091e-16 ≤ RADN/2^(SB+aC+aN)). -/
theorem V_be_sound (x : Fin 8) (j : Fin 63) (k : Fin 16) :
    |tabR V_be_WB V_be_OFF 16 VP_be 71 (x.val * 63 + j.val) k.val -
        ∑ e : Fin 64, cent (W.θ2.toL2W.v1 x j) e * colR BE 67 k.val e| ≤
      (V_be_RADN : ℝ) / 2 ^ (71 + (32 + (38 + (38 + (6 + 67)))) + (27 + (6 + 35) + (38 + (38 + (6 + 67))))) := by
  have hn : x.val * 63 + j.val < AT.length := by simp only [AT, List.length_map, List.length_range]; omega
  obtain ⟨_, hP, hs, hr⟩ := V_be_rows _ hn
  simp only [AT, List.getElem_map, List.getElem_range] at hs hr
  rw [show (x.val * 63 + j.val) / 63 = x.val by omega, show (x.val * 63 + j.val) % 63 = j.val by omega] at hs hr
  rw [V_be_KP_eq, V_be_KC_eq, V_be_KN_eq] at hr
  exact vrow_sound (e0 x.val j.val) G1 B1 WV1 WO1 BE G_be 35 27 32 38 38 67 71 128 V_be_RADN _ _
    V_be_WB V_be_OFF 16 VP_be _ k.val (e0_len x j) G1_len B1_len WV1_len WV1_row WO1_len WO1_row
    (by rw [G_be_len]; exact k.isLt) (VBE_col k) (G_be_ok k) hP k.isLt hs hr
    _ (e0_lR x j) _ _ g_lR b_lR _ _ Wv_eq Wo_eq

set_option exponentiation.threshold 1000 in
theorem V_pV_KP_eq : V_pV_KP = 2 ^ ((32 + (38 + (38 + (6 + 64)))) + (27 + (6 + 35) + (38 + (38 + (6 + 64))))) := by norm_num [V_pV_KP]
set_option exponentiation.threshold 1000 in
theorem V_pV_KC_eq : V_pV_KC = 2 ^ (74 + (27 + (6 + 35) + (38 + (38 + (6 + 64))))) := by norm_num [V_pV_KC]
set_option exponentiation.threshold 1000 in
theorem V_pV_KN_eq : V_pV_KN = 2 ^ (128 + 74 + (32 + (38 + (38 + (6 + 64))))) := by norm_num [V_pV_KN]
theorem G_pV_len : G_pV.length = 16 := by decide +kernel
theorem VPV_col : ∀ k : Fin 16, (PV.getD k.val []).length = 64 := by decide +kernel
theorem G_pV_ok : ∀ k : Fin 16, G_pV.getD k.val [] = matvecL WV1 (matvecL WO1 (cent64 (PV.getD k.val []))) := by
  intro k; fin_cases k
  exacts [G_pV_ok_0, G_pV_ok_1, G_pV_ok_2, G_pV_ok_3, G_pV_ok_4, G_pV_ok_5, G_pV_ok_6, G_pV_ok_7, G_pV_ok_8, G_pV_ok_9, G_pV_ok_10, G_pV_ok_11, G_pV_ok_12, G_pV_ok_13, G_pV_ok_14, G_pV_ok_15]
theorem V_pV_rows (n : ℕ) (hn : n < AT.length) :
    ∃ (_ : n < SIG.length) (hP : n < VP_pV.length), chkSig 35 128 (cent64 (e0 AT[n].1 AT[n].2)) SIG[n].1 SIG[n].2 = true ∧
      chkVRow V_pV_KP V_pV_KC V_pV_KN V_pV_RADN G_pV (hadL G1 (cent64 (e0 AT[n].1 AT[n].2))) B1 SIG[n].1 SIG[n].2
        (unpk V_pV_WB V_pV_OFF 16 VP_pV[n]) = true :=
  chkVAtoms_all _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 32 16 (by simp [AT]) (by
    intro c hc
    interval_cases c
    exacts [V_pV_0.ok0, V_pV_0.ok1, V_pV_0.ok2, V_pV_0.ok3, V_pV_1.ok4, V_pV_1.ok5, V_pV_1.ok6, V_pV_1.ok7, V_pV_2.ok8, V_pV_2.ok9, V_pV_2.ok10, V_pV_2.ok11, V_pV_3.ok12, V_pV_3.ok13, V_pV_3.ok14, V_pV_3.ok15]) n hn
/-- **V_pV certified** (radius 5.726e-16 ≤ RADN/2^(SB+aC+aN)). -/
theorem V_pV_sound (x : Fin 8) (j : Fin 63) (k : Fin 16) :
    |tabR V_pV_WB V_pV_OFF 16 VP_pV 74 (x.val * 63 + j.val) k.val -
        ∑ e : Fin 64, cent (W.θ2.toL2W.v1 x j) e * colR PV 64 k.val e| ≤
      (V_pV_RADN : ℝ) / 2 ^ (74 + (32 + (38 + (38 + (6 + 64)))) + (27 + (6 + 35) + (38 + (38 + (6 + 64))))) := by
  have hn : x.val * 63 + j.val < AT.length := by simp only [AT, List.length_map, List.length_range]; omega
  obtain ⟨_, hP, hs, hr⟩ := V_pV_rows _ hn
  simp only [AT, List.getElem_map, List.getElem_range] at hs hr
  rw [show (x.val * 63 + j.val) / 63 = x.val by omega, show (x.val * 63 + j.val) % 63 = j.val by omega] at hs hr
  rw [V_pV_KP_eq, V_pV_KC_eq, V_pV_KN_eq] at hr
  exact vrow_sound (e0 x.val j.val) G1 B1 WV1 WO1 PV G_pV 35 27 32 38 38 64 74 128 V_pV_RADN _ _
    V_pV_WB V_pV_OFF 16 VP_pV _ k.val (e0_len x j) G1_len B1_len WV1_len WV1_row WO1_len WO1_row
    (by rw [G_pV_len]; exact k.isLt) (VPV_col k) (G_pV_ok k) hP k.isLt hs hr
    _ (e0_lR x j) _ _ g_lR b_lR _ _ Wv_eq Wo_eq

set_option exponentiation.threshold 1000 in
theorem V_qy_KP_eq : V_qy_KP = 2 ^ ((32 + (38 + (38 + (6 + 70)))) + (27 + (6 + 35) + (38 + (38 + (6 + 70))))) := by norm_num [V_qy_KP]
set_option exponentiation.threshold 1000 in
theorem V_qy_KC_eq : V_qy_KC = 2 ^ (75 + (27 + (6 + 35) + (38 + (38 + (6 + 70))))) := by norm_num [V_qy_KC]
set_option exponentiation.threshold 1000 in
theorem V_qy_KN_eq : V_qy_KN = 2 ^ (128 + 75 + (32 + (38 + (38 + (6 + 70))))) := by norm_num [V_qy_KN]
theorem G_qy_len : G_qy.length = 16 := by decide +kernel
theorem VQY_col : ∀ k : Fin 16, (QY.getD k.val []).length = 64 := by decide +kernel
theorem G_qy_ok : ∀ k : Fin 16, G_qy.getD k.val [] = matvecL WV1 (matvecL WO1 (cent64 (QY.getD k.val []))) := by
  intro k; fin_cases k
  exacts [G_qy_ok_0, G_qy_ok_1, G_qy_ok_2, G_qy_ok_3, G_qy_ok_4, G_qy_ok_5, G_qy_ok_6, G_qy_ok_7, G_qy_ok_8, G_qy_ok_9, G_qy_ok_10, G_qy_ok_11, G_qy_ok_12, G_qy_ok_13, G_qy_ok_14, G_qy_ok_15]
theorem V_qy_rows (n : ℕ) (hn : n < AT.length) :
    ∃ (_ : n < SIG.length) (hP : n < VP_qy.length), chkSig 35 128 (cent64 (e0 AT[n].1 AT[n].2)) SIG[n].1 SIG[n].2 = true ∧
      chkVRow V_qy_KP V_qy_KC V_qy_KN V_qy_RADN G_qy (hadL G1 (cent64 (e0 AT[n].1 AT[n].2))) B1 SIG[n].1 SIG[n].2
        (unpk V_qy_WB V_qy_OFF 16 VP_qy[n]) = true :=
  chkVAtoms_all _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 32 16 (by simp [AT]) (by
    intro c hc
    interval_cases c
    exacts [V_qy_0.ok0, V_qy_0.ok1, V_qy_0.ok2, V_qy_0.ok3, V_qy_1.ok4, V_qy_1.ok5, V_qy_1.ok6, V_qy_1.ok7, V_qy_2.ok8, V_qy_2.ok9, V_qy_2.ok10, V_qy_2.ok11, V_qy_3.ok12, V_qy_3.ok13, V_qy_3.ok14, V_qy_3.ok15]) n hn
/-- **V_qy certified** (radius 6.661e-16 ≤ RADN/2^(SB+aC+aN)). -/
theorem V_qy_sound (x : Fin 8) (j : Fin 63) (k : Fin 16) :
    |tabR V_qy_WB V_qy_OFF 16 VP_qy 75 (x.val * 63 + j.val) k.val -
        ∑ e : Fin 64, cent (W.θ2.toL2W.v1 x j) e * colR QY 70 k.val e| ≤
      (V_qy_RADN : ℝ) / 2 ^ (75 + (32 + (38 + (38 + (6 + 70)))) + (27 + (6 + 35) + (38 + (38 + (6 + 70))))) := by
  have hn : x.val * 63 + j.val < AT.length := by simp only [AT, List.length_map, List.length_range]; omega
  obtain ⟨_, hP, hs, hr⟩ := V_qy_rows _ hn
  simp only [AT, List.getElem_map, List.getElem_range] at hs hr
  rw [show (x.val * 63 + j.val) / 63 = x.val by omega, show (x.val * 63 + j.val) % 63 = j.val by omega] at hs hr
  rw [V_qy_KP_eq, V_qy_KC_eq, V_qy_KN_eq] at hr
  exact vrow_sound (e0 x.val j.val) G1 B1 WV1 WO1 QY G_qy 35 27 32 38 38 70 75 128 V_qy_RADN _ _
    V_qy_WB V_qy_OFF 16 VP_qy _ k.val (e0_len x j) G1_len B1_len WV1_len WV1_row WO1_len WO1_row
    (by rw [G_qy_len]; exact k.isLt) (VQY_col k) (G_qy_ok k) hP k.isLt hs hr
    _ (e0_lR x j) _ _ g_lR b_lR _ _ Wv_eq Wo_eq

set_option exponentiation.threshold 1000 in
theorem V_Fq_KP_eq : V_Fq_KP = 2 ^ ((32 + (38 + (38 + (6 + 172)))) + (27 + (6 + 35) + (38 + (38 + (6 + 172))))) := by norm_num [V_Fq_KP]
set_option exponentiation.threshold 1000 in
theorem V_Fq_KC_eq : V_Fq_KC = 2 ^ (77 + (27 + (6 + 35) + (38 + (38 + (6 + 172))))) := by norm_num [V_Fq_KC]
set_option exponentiation.threshold 1000 in
theorem V_Fq_KN_eq : V_Fq_KN = 2 ^ (128 + 77 + (32 + (38 + (38 + (6 + 172))))) := by norm_num [V_Fq_KN]
theorem G_Fq_len : G_Fq.length = 16 := by decide +kernel
theorem VFQ_col : ∀ k : Fin 16, (FQ.getD k.val []).length = 64 := by decide +kernel
theorem G_Fq_ok : ∀ k : Fin 16, G_Fq.getD k.val [] = matvecL WV1 (matvecL WO1 (cent64 (FQ.getD k.val []))) := by
  intro k; fin_cases k
  exacts [G_Fq_ok_0, G_Fq_ok_1, G_Fq_ok_2, G_Fq_ok_3, G_Fq_ok_4, G_Fq_ok_5, G_Fq_ok_6, G_Fq_ok_7, G_Fq_ok_8, G_Fq_ok_9, G_Fq_ok_10, G_Fq_ok_11, G_Fq_ok_12, G_Fq_ok_13, G_Fq_ok_14, G_Fq_ok_15]
theorem V_Fq_rows (n : ℕ) (hn : n < AT.length) :
    ∃ (_ : n < SIG.length) (hP : n < VP_Fq.length), chkSig 35 128 (cent64 (e0 AT[n].1 AT[n].2)) SIG[n].1 SIG[n].2 = true ∧
      chkVRow V_Fq_KP V_Fq_KC V_Fq_KN V_Fq_RADN G_Fq (hadL G1 (cent64 (e0 AT[n].1 AT[n].2))) B1 SIG[n].1 SIG[n].2
        (unpk V_Fq_WB V_Fq_OFF 16 VP_Fq[n]) = true :=
  chkVAtoms_all _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 32 16 (by simp [AT]) (by
    intro c hc
    interval_cases c
    exacts [V_Fq_0.ok0, V_Fq_0.ok1, V_Fq_0.ok2, V_Fq_0.ok3, V_Fq_1.ok4, V_Fq_1.ok5, V_Fq_1.ok6, V_Fq_1.ok7, V_Fq_2.ok8, V_Fq_2.ok9, V_Fq_2.ok10, V_Fq_2.ok11, V_Fq_3.ok12, V_Fq_3.ok13, V_Fq_3.ok14, V_Fq_3.ok15]) n hn
/-- **V_Fq certified** (radius 2.778e-15 ≤ RADN/2^(SB+aC+aN)). -/
theorem V_Fq_sound (x : Fin 8) (j : Fin 63) (k : Fin 16) :
    |tabR V_Fq_WB V_Fq_OFF 16 VP_Fq 77 (x.val * 63 + j.val) k.val -
        ∑ e : Fin 64, cent (W.θ2.toL2W.v1 x j) e * colR FQ 172 k.val e| ≤
      (V_Fq_RADN : ℝ) / 2 ^ (77 + (32 + (38 + (38 + (6 + 172)))) + (27 + (6 + 35) + (38 + (38 + (6 + 172))))) := by
  have hn : x.val * 63 + j.val < AT.length := by simp only [AT, List.length_map, List.length_range]; omega
  obtain ⟨_, hP, hs, hr⟩ := V_Fq_rows _ hn
  simp only [AT, List.getElem_map, List.getElem_range] at hs hr
  rw [show (x.val * 63 + j.val) / 63 = x.val by omega, show (x.val * 63 + j.val) % 63 = j.val by omega] at hs hr
  rw [V_Fq_KP_eq, V_Fq_KC_eq, V_Fq_KN_eq] at hr
  exact vrow_sound (e0 x.val j.val) G1 B1 WV1 WO1 FQ G_Fq 35 27 32 38 38 172 77 128 V_Fq_RADN _ _
    V_Fq_WB V_Fq_OFF 16 VP_Fq _ k.val (e0_len x j) G1_len B1_len WV1_len WV1_row WO1_len WO1_row
    (by rw [G_Fq_len]; exact k.isLt) (VFQ_col k) (G_Fq_ok k) hP k.isLt hs hr
    _ (e0_lR x j) _ _ g_lR b_lR _ _ Wv_eq Wo_eq

set_option exponentiation.threshold 1000 in
theorem V_Fr_KP_eq : V_Fr_KP = 2 ^ ((32 + (38 + (38 + (6 + 173)))) + (27 + (6 + 35) + (38 + (38 + (6 + 173))))) := by norm_num [V_Fr_KP]
set_option exponentiation.threshold 1000 in
theorem V_Fr_KC_eq : V_Fr_KC = 2 ^ (75 + (27 + (6 + 35) + (38 + (38 + (6 + 173))))) := by norm_num [V_Fr_KC]
set_option exponentiation.threshold 1000 in
theorem V_Fr_KN_eq : V_Fr_KN = 2 ^ (128 + 75 + (32 + (38 + (38 + (6 + 173))))) := by norm_num [V_Fr_KN]
theorem G_Fr_len : G_Fr.length = 8 := by decide +kernel
theorem VFR_col : ∀ k : Fin 8, (FR.getD k.val []).length = 64 := by decide +kernel
theorem G_Fr_ok : ∀ k : Fin 8, G_Fr.getD k.val [] = matvecL WV1 (matvecL WO1 (cent64 (FR.getD k.val []))) := by
  intro k; fin_cases k
  exacts [G_Fr_ok_0, G_Fr_ok_1, G_Fr_ok_2, G_Fr_ok_3, G_Fr_ok_4, G_Fr_ok_5, G_Fr_ok_6, G_Fr_ok_7]
theorem V_Fr_rows (n : ℕ) (hn : n < AT.length) :
    ∃ (_ : n < SIG.length) (hP : n < VP_Fr.length), chkSig 35 128 (cent64 (e0 AT[n].1 AT[n].2)) SIG[n].1 SIG[n].2 = true ∧
      chkVRow V_Fr_KP V_Fr_KC V_Fr_KN V_Fr_RADN G_Fr (hadL G1 (cent64 (e0 AT[n].1 AT[n].2))) B1 SIG[n].1 SIG[n].2
        (unpk V_Fr_WB V_Fr_OFF 8 VP_Fr[n]) = true :=
  chkVAtoms_all _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 32 16 (by simp [AT]) (by
    intro c hc
    interval_cases c
    exacts [V_Fr_0.ok0, V_Fr_0.ok1, V_Fr_0.ok2, V_Fr_0.ok3, V_Fr_1.ok4, V_Fr_1.ok5, V_Fr_1.ok6, V_Fr_1.ok7, V_Fr_2.ok8, V_Fr_2.ok9, V_Fr_2.ok10, V_Fr_2.ok11, V_Fr_3.ok12, V_Fr_3.ok13, V_Fr_3.ok14, V_Fr_3.ok15]) n hn
/-- **V_Fr certified** (radius 4.824e-16 ≤ RADN/2^(SB+aC+aN)). -/
theorem V_Fr_sound (x : Fin 8) (j : Fin 63) (k : Fin 8) :
    |tabR V_Fr_WB V_Fr_OFF 8 VP_Fr 75 (x.val * 63 + j.val) k.val -
        ∑ e : Fin 64, cent (W.θ2.toL2W.v1 x j) e * colR FR 173 k.val e| ≤
      (V_Fr_RADN : ℝ) / 2 ^ (75 + (32 + (38 + (38 + (6 + 173)))) + (27 + (6 + 35) + (38 + (38 + (6 + 173))))) := by
  have hn : x.val * 63 + j.val < AT.length := by simp only [AT, List.length_map, List.length_range]; omega
  obtain ⟨_, hP, hs, hr⟩ := V_Fr_rows _ hn
  simp only [AT, List.getElem_map, List.getElem_range] at hs hr
  rw [show (x.val * 63 + j.val) / 63 = x.val by omega, show (x.val * 63 + j.val) % 63 = j.val by omega] at hs hr
  rw [V_Fr_KP_eq, V_Fr_KC_eq, V_Fr_KN_eq] at hr
  exact vrow_sound (e0 x.val j.val) G1 B1 WV1 WO1 FR G_Fr 35 27 32 38 38 173 75 128 V_Fr_RADN _ _
    V_Fr_WB V_Fr_OFF 8 VP_Fr _ k.val (e0_len x j) G1_len B1_len WV1_len WV1_row WO1_len WO1_row
    (by rw [G_Fr_len]; exact k.isLt) (VFR_col k) (G_Fr_ok k) hP k.isLt hs hr
    _ (e0_lR x j) _ _ g_lR b_lR _ _ Wv_eq Wo_eq

end FiveAxioms.FC.T2
