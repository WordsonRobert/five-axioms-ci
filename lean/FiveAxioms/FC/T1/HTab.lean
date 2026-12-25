import FiveAxioms.FC.HSem
import FiveAxioms.FC.T1.H_al
import FiveAxioms.FC.T1.H_be
import FiveAxioms.FC.T1.H_pV
import FiveAxioms.FC.T1.H_qy
import FiveAxioms.FC.T1.H_Fq
import FiveAxioms.FC.T1.H_Fr

/-! FC6 H tables, seed 1: |H_f(x, j)_k − cent(e0_θ(x, j)) · F_f[:, k]| ≤ r_f for every token, position and column. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T1
open FiveAxioms FiveAxioms.X FiveAxioms.FC.Tab

theorem eI_len : ∀ x : Fin 8, (FiveAxioms.A8.D1_eI.getD x.val []).length = 64 := by decide
theorem pI_len : ∀ j : Fin 63, (FiveAxioms.A8.D1_pI.getD j.val []).length = 64 := by decide
theorem AT_get (x : Fin 8) (j : Fin 63) (h : x.val * 63 + j.val < AT.length) : AT[x.val * 63 + j.val] = (x.val, j.val) := by
  simp only [AT, List.getElem_map, List.getElem_range]
  ext <;> simp <;> omega
theorem e0_eq (x : Fin 8) (j : Fin 63) : W.θ1.toL2W.e0 x j = e0R FiveAxioms.A8.D1_eI FiveAxioms.A8.D1_pI 36 x.val j.val := by
  funext e; simp only [L2W.e0, W.θ1, FiveAxioms.A8.D1, L1Data.θ, e0R]; push_cast; ring

theorem H_al_A_eq : H_al_A = 64 * 2 ^ 36 * 2 ^ 65 := by norm_num [H_al_A]
theorem H_al_B_eq : H_al_B = 2 ^ 74 := by norm_num [H_al_B]
theorem AL_len : AL.length = 16 := by decide
theorem AL_col : ∀ k : Fin 16, (AL.getD k.val []).length = 64 := by decide
/-- **H_al certified** (radius 3.117e-17 ≤ RADN/(A·B)). -/
theorem H_al_sound (x : Fin 8) (j : Fin 63) (k : Fin 16) :
    |tabR H_al_WB H_al_OFF 16 HP_al 74 (x.val * 63 + j.val) k.val -
        ∑ e : Fin 64, cent (W.θ1.toL2W.e0 x j) e * colR AL 65 k.val e| ≤
      (H_al_RADN : ℝ) / ((64 * 2 ^ 36 * 2 ^ 65) * 2 ^ 74) := by
  have hn : x.val * 63 + j.val < AT.length := by simp only [AT, List.length_map, List.length_range]; omega
  obtain ⟨hp, h⟩ := H_al_rows _ hn
  simp only [AT, List.getElem_map, List.getElem_range] at h
  rw [show (x.val * 63 + j.val) / 63 = x.val by omega, show (x.val * 63 + j.val) % 63 = j.val by omega, H_al_A_eq, H_al_B_eq] at h
  rw [e0_eq]
  exact hrow_sound _ _ _ 36 65 74 _ _ _ _ _ x.val j.val _ k.val hp h (eI_len x) (pI_len j)
    (by rw [AL_len]; exact k.isLt) k.isLt (AL_col k)

theorem H_be_A_eq : H_be_A = 64 * 2 ^ 36 * 2 ^ 64 := by norm_num [H_be_A]
theorem H_be_B_eq : H_be_B = 2 ^ 73 := by norm_num [H_be_B]
theorem BE_len : BE.length = 16 := by decide
theorem BE_col : ∀ k : Fin 16, (BE.getD k.val []).length = 64 := by decide
/-- **H_be certified** (radius 3.513e-17 ≤ RADN/(A·B)). -/
theorem H_be_sound (x : Fin 8) (j : Fin 63) (k : Fin 16) :
    |tabR H_be_WB H_be_OFF 16 HP_be 73 (x.val * 63 + j.val) k.val -
        ∑ e : Fin 64, cent (W.θ1.toL2W.e0 x j) e * colR BE 64 k.val e| ≤
      (H_be_RADN : ℝ) / ((64 * 2 ^ 36 * 2 ^ 64) * 2 ^ 73) := by
  have hn : x.val * 63 + j.val < AT.length := by simp only [AT, List.length_map, List.length_range]; omega
  obtain ⟨hp, h⟩ := H_be_rows _ hn
  simp only [AT, List.getElem_map, List.getElem_range] at h
  rw [show (x.val * 63 + j.val) / 63 = x.val by omega, show (x.val * 63 + j.val) % 63 = j.val by omega, H_be_A_eq, H_be_B_eq] at h
  rw [e0_eq]
  exact hrow_sound _ _ _ 36 64 73 _ _ _ _ _ x.val j.val _ k.val hp h (eI_len x) (pI_len j)
    (by rw [BE_len]; exact k.isLt) k.isLt (BE_col k)

theorem H_pV_A_eq : H_pV_A = 64 * 2 ^ 36 * 2 ^ 64 := by norm_num [H_pV_A]
theorem H_pV_B_eq : H_pV_B = 2 ^ 76 := by norm_num [H_pV_B]
theorem PV_len : PV.length = 16 := by decide
theorem PV_col : ∀ k : Fin 16, (PV.getD k.val []).length = 64 := by decide
/-- **H_pV certified** (radius 3.068e-17 ≤ RADN/(A·B)). -/
theorem H_pV_sound (x : Fin 8) (j : Fin 63) (k : Fin 16) :
    |tabR H_pV_WB H_pV_OFF 16 HP_pV 76 (x.val * 63 + j.val) k.val -
        ∑ e : Fin 64, cent (W.θ1.toL2W.e0 x j) e * colR PV 64 k.val e| ≤
      (H_pV_RADN : ℝ) / ((64 * 2 ^ 36 * 2 ^ 64) * 2 ^ 76) := by
  have hn : x.val * 63 + j.val < AT.length := by simp only [AT, List.length_map, List.length_range]; omega
  obtain ⟨hp, h⟩ := H_pV_rows _ hn
  simp only [AT, List.getElem_map, List.getElem_range] at h
  rw [show (x.val * 63 + j.val) / 63 = x.val by omega, show (x.val * 63 + j.val) % 63 = j.val by omega, H_pV_A_eq, H_pV_B_eq] at h
  rw [e0_eq]
  exact hrow_sound _ _ _ 36 64 76 _ _ _ _ _ x.val j.val _ k.val hp h (eI_len x) (pI_len j)
    (by rw [PV_len]; exact k.isLt) k.isLt (PV_col k)

theorem H_qy_A_eq : H_qy_A = 64 * 2 ^ 36 * 2 ^ 71 := by norm_num [H_qy_A]
theorem H_qy_B_eq : H_qy_B = 2 ^ 73 := by norm_num [H_qy_B]
theorem QY_len : QY.length = 16 := by decide
theorem QY_col : ∀ k : Fin 16, (QY.getD k.val []).length = 64 := by decide
/-- **H_qy certified** (radius 4.640e-17 ≤ RADN/(A·B)). -/
theorem H_qy_sound (x : Fin 8) (j : Fin 63) (k : Fin 16) :
    |tabR H_qy_WB H_qy_OFF 16 HP_qy 73 (x.val * 63 + j.val) k.val -
        ∑ e : Fin 64, cent (W.θ1.toL2W.e0 x j) e * colR QY 71 k.val e| ≤
      (H_qy_RADN : ℝ) / ((64 * 2 ^ 36 * 2 ^ 71) * 2 ^ 73) := by
  have hn : x.val * 63 + j.val < AT.length := by simp only [AT, List.length_map, List.length_range]; omega
  obtain ⟨hp, h⟩ := H_qy_rows _ hn
  simp only [AT, List.getElem_map, List.getElem_range] at h
  rw [show (x.val * 63 + j.val) / 63 = x.val by omega, show (x.val * 63 + j.val) % 63 = j.val by omega, H_qy_A_eq, H_qy_B_eq] at h
  rw [e0_eq]
  exact hrow_sound _ _ _ 36 71 73 _ _ _ _ _ x.val j.val _ k.val hp h (eI_len x) (pI_len j)
    (by rw [QY_len]; exact k.isLt) k.isLt (QY_col k)

theorem H_Fq_A_eq : H_Fq_A = 64 * 2 ^ 36 * 2 ^ 170 := by norm_num [H_Fq_A]
theorem H_Fq_B_eq : H_Fq_B = 2 ^ 77 := by norm_num [H_Fq_B]
theorem FQ_len : FQ.length = 16 := by decide
theorem FQ_col : ∀ k : Fin 16, (FQ.getD k.val []).length = 64 := by decide
/-- **H_Fq certified** (radius 6.991e-16 ≤ RADN/(A·B)). -/
theorem H_Fq_sound (x : Fin 8) (j : Fin 63) (k : Fin 16) :
    |tabR H_Fq_WB H_Fq_OFF 16 HP_Fq 77 (x.val * 63 + j.val) k.val -
        ∑ e : Fin 64, cent (W.θ1.toL2W.e0 x j) e * colR FQ 170 k.val e| ≤
      (H_Fq_RADN : ℝ) / ((64 * 2 ^ 36 * 2 ^ 170) * 2 ^ 77) := by
  have hn : x.val * 63 + j.val < AT.length := by simp only [AT, List.length_map, List.length_range]; omega
  obtain ⟨hp, h⟩ := H_Fq_rows _ hn
  simp only [AT, List.getElem_map, List.getElem_range] at h
  rw [show (x.val * 63 + j.val) / 63 = x.val by omega, show (x.val * 63 + j.val) % 63 = j.val by omega, H_Fq_A_eq, H_Fq_B_eq] at h
  rw [e0_eq]
  exact hrow_sound _ _ _ 36 170 77 _ _ _ _ _ x.val j.val _ k.val hp h (eI_len x) (pI_len j)
    (by rw [FQ_len]; exact k.isLt) k.isLt (FQ_col k)

theorem H_Fr_A_eq : H_Fr_A = 64 * 2 ^ 36 * 2 ^ 172 := by norm_num [H_Fr_A]
theorem H_Fr_B_eq : H_Fr_B = 2 ^ 74 := by norm_num [H_Fr_B]
theorem FR_len : FR.length = 8 := by decide
theorem FR_col : ∀ k : Fin 8, (FR.getD k.val []).length = 64 := by decide
/-- **H_Fr certified** (radius 1.137e-16 ≤ RADN/(A·B)). -/
theorem H_Fr_sound (x : Fin 8) (j : Fin 63) (k : Fin 8) :
    |tabR H_Fr_WB H_Fr_OFF 8 HP_Fr 74 (x.val * 63 + j.val) k.val -
        ∑ e : Fin 64, cent (W.θ1.toL2W.e0 x j) e * colR FR 172 k.val e| ≤
      (H_Fr_RADN : ℝ) / ((64 * 2 ^ 36 * 2 ^ 172) * 2 ^ 74) := by
  have hn : x.val * 63 + j.val < AT.length := by simp only [AT, List.length_map, List.length_range]; omega
  obtain ⟨hp, h⟩ := H_Fr_rows _ hn
  simp only [AT, List.getElem_map, List.getElem_range] at h
  rw [show (x.val * 63 + j.val) / 63 = x.val by omega, show (x.val * 63 + j.val) % 63 = j.val by omega, H_Fr_A_eq, H_Fr_B_eq] at h
  rw [e0_eq]
  exact hrow_sound _ _ _ 36 172 74 _ _ _ _ _ x.val j.val _ k.val hp h (eI_len x) (pI_len j)
    (by rw [FR_len]; exact k.isLt) k.isLt (FR_col k)

end FiveAxioms.FC.T1
