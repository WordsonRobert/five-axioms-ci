import FiveAxioms.FC.HSem
import FiveAxioms.FC.T4.H_al
import FiveAxioms.FC.T4.H_be
import FiveAxioms.FC.T4.H_pV
import FiveAxioms.FC.T4.H_qy
import FiveAxioms.FC.T4.H_Fq
import FiveAxioms.FC.T4.H_Fr

/-! FC6 H tables, seed 4: |H_f(x, j)_k − cent(e0_θ(x, j)) · F_f[:, k]| ≤ r_f for every token, position and column. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T4
open FiveAxioms FiveAxioms.X FiveAxioms.FC.Tab

theorem eI_len : ∀ x : Fin 8, (FiveAxioms.A8.D4_eI.getD x.val []).length = 64 := by decide
theorem pI_len : ∀ j : Fin 63, (FiveAxioms.A8.D4_pI.getD j.val []).length = 64 := by decide
theorem AT_get (x : Fin 8) (j : Fin 63) (h : x.val * 63 + j.val < AT.length) : AT[x.val * 63 + j.val] = (x.val, j.val) := by
  simp only [AT, List.getElem_map, List.getElem_range]
  ext <;> simp <;> omega
theorem e0_eq (x : Fin 8) (j : Fin 63) : W.θ4.toL2W.e0 x j = e0R FiveAxioms.A8.D4_eI FiveAxioms.A8.D4_pI 36 x.val j.val := by
  funext e; simp only [L2W.e0, W.θ4, FiveAxioms.A8.D4, L1Data.θ, e0R]; push_cast; ring

theorem H_al_A_eq : H_al_A = 64 * 2 ^ 36 * 2 ^ 65 := by norm_num [H_al_A]
theorem H_al_B_eq : H_al_B = 2 ^ 74 := by norm_num [H_al_B]
theorem AL_len : AL.length = 16 := by decide
theorem AL_col : ∀ k : Fin 16, (AL.getD k.val []).length = 64 := by decide
/-- **H_al certified** (radius 3.274e-17 ≤ RADN/(A·B)). -/
theorem H_al_sound (x : Fin 8) (j : Fin 63) (k : Fin 16) :
    |tabR H_al_WB H_al_OFF 16 HP_al 74 (x.val * 63 + j.val) k.val -
        ∑ e : Fin 64, cent (W.θ4.toL2W.e0 x j) e * colR AL 65 k.val e| ≤
      (H_al_RADN : ℝ) / ((64 * 2 ^ 36 * 2 ^ 65) * 2 ^ 74) := by
  have hn : x.val * 63 + j.val < AT.length := by simp only [AT, List.length_map, List.length_range]; omega
  obtain ⟨hp, h⟩ := H_al_rows _ hn
  simp only [AT, List.getElem_map, List.getElem_range] at h
  rw [show (x.val * 63 + j.val) / 63 = x.val by omega, show (x.val * 63 + j.val) % 63 = j.val by omega, H_al_A_eq, H_al_B_eq] at h
  rw [e0_eq]
  exact hrow_sound _ _ _ 36 65 74 _ _ _ _ _ x.val j.val _ k.val hp h (eI_len x) (pI_len j)
    (by rw [AL_len]; exact k.isLt) k.isLt (AL_col k)

theorem H_be_A_eq : H_be_A = 64 * 2 ^ 36 * 2 ^ 65 := by norm_num [H_be_A]
theorem H_be_B_eq : H_be_B = 2 ^ 72 := by norm_num [H_be_B]
theorem BE_len : BE.length = 16 := by decide
theorem BE_col : ∀ k : Fin 16, (BE.getD k.val []).length = 64 := by decide
/-- **H_be certified** (radius 3.469e-17 ≤ RADN/(A·B)). -/
theorem H_be_sound (x : Fin 8) (j : Fin 63) (k : Fin 16) :
    |tabR H_be_WB H_be_OFF 16 HP_be 72 (x.val * 63 + j.val) k.val -
        ∑ e : Fin 64, cent (W.θ4.toL2W.e0 x j) e * colR BE 65 k.val e| ≤
      (H_be_RADN : ℝ) / ((64 * 2 ^ 36 * 2 ^ 65) * 2 ^ 72) := by
  have hn : x.val * 63 + j.val < AT.length := by simp only [AT, List.length_map, List.length_range]; omega
  obtain ⟨hp, h⟩ := H_be_rows _ hn
  simp only [AT, List.getElem_map, List.getElem_range] at h
  rw [show (x.val * 63 + j.val) / 63 = x.val by omega, show (x.val * 63 + j.val) % 63 = j.val by omega, H_be_A_eq, H_be_B_eq] at h
  rw [e0_eq]
  exact hrow_sound _ _ _ 36 65 72 _ _ _ _ _ x.val j.val _ k.val hp h (eI_len x) (pI_len j)
    (by rw [BE_len]; exact k.isLt) k.isLt (BE_col k)

theorem H_pV_A_eq : H_pV_A = 64 * 2 ^ 36 * 2 ^ 63 := by norm_num [H_pV_A]
theorem H_pV_B_eq : H_pV_B = 2 ^ 73 := by norm_num [H_pV_B]
theorem PV_len : PV.length = 16 := by decide
theorem PV_col : ∀ k : Fin 16, (PV.getD k.val []).length = 64 := by decide
/-- **H_pV certified** (radius 3.231e-17 ≤ RADN/(A·B)). -/
theorem H_pV_sound (x : Fin 8) (j : Fin 63) (k : Fin 16) :
    |tabR H_pV_WB H_pV_OFF 16 HP_pV 73 (x.val * 63 + j.val) k.val -
        ∑ e : Fin 64, cent (W.θ4.toL2W.e0 x j) e * colR PV 63 k.val e| ≤
      (H_pV_RADN : ℝ) / ((64 * 2 ^ 36 * 2 ^ 63) * 2 ^ 73) := by
  have hn : x.val * 63 + j.val < AT.length := by simp only [AT, List.length_map, List.length_range]; omega
  obtain ⟨hp, h⟩ := H_pV_rows _ hn
  simp only [AT, List.getElem_map, List.getElem_range] at h
  rw [show (x.val * 63 + j.val) / 63 = x.val by omega, show (x.val * 63 + j.val) % 63 = j.val by omega, H_pV_A_eq, H_pV_B_eq] at h
  rw [e0_eq]
  exact hrow_sound _ _ _ 36 63 73 _ _ _ _ _ x.val j.val _ k.val hp h (eI_len x) (pI_len j)
    (by rw [PV_len]; exact k.isLt) k.isLt (PV_col k)

theorem H_qy_A_eq : H_qy_A = 64 * 2 ^ 36 * 2 ^ 70 := by norm_num [H_qy_A]
theorem H_qy_B_eq : H_qy_B = 2 ^ 72 := by norm_num [H_qy_B]
theorem QY_len : QY.length = 16 := by decide
theorem QY_col : ∀ k : Fin 16, (QY.getD k.val []).length = 64 := by decide
/-- **H_qy certified** (radius 4.944e-17 ≤ RADN/(A·B)). -/
theorem H_qy_sound (x : Fin 8) (j : Fin 63) (k : Fin 16) :
    |tabR H_qy_WB H_qy_OFF 16 HP_qy 72 (x.val * 63 + j.val) k.val -
        ∑ e : Fin 64, cent (W.θ4.toL2W.e0 x j) e * colR QY 70 k.val e| ≤
      (H_qy_RADN : ℝ) / ((64 * 2 ^ 36 * 2 ^ 70) * 2 ^ 72) := by
  have hn : x.val * 63 + j.val < AT.length := by simp only [AT, List.length_map, List.length_range]; omega
  obtain ⟨hp, h⟩ := H_qy_rows _ hn
  simp only [AT, List.getElem_map, List.getElem_range] at h
  rw [show (x.val * 63 + j.val) / 63 = x.val by omega, show (x.val * 63 + j.val) % 63 = j.val by omega, H_qy_A_eq, H_qy_B_eq] at h
  rw [e0_eq]
  exact hrow_sound _ _ _ 36 70 72 _ _ _ _ _ x.val j.val _ k.val hp h (eI_len x) (pI_len j)
    (by rw [QY_len]; exact k.isLt) k.isLt (QY_col k)

theorem H_Fq_A_eq : H_Fq_A = 64 * 2 ^ 36 * 2 ^ 169 := by norm_num [H_Fq_A]
theorem H_Fq_B_eq : H_Fq_B = 2 ^ 75 := by norm_num [H_Fq_B]
theorem FQ_len : FQ.length = 16 := by decide
theorem FQ_col : ∀ k : Fin 16, (FQ.getD k.val []).length = 64 := by decide
/-- **H_Fq certified** (radius 5.516e-16 ≤ RADN/(A·B)). -/
theorem H_Fq_sound (x : Fin 8) (j : Fin 63) (k : Fin 16) :
    |tabR H_Fq_WB H_Fq_OFF 16 HP_Fq 75 (x.val * 63 + j.val) k.val -
        ∑ e : Fin 64, cent (W.θ4.toL2W.e0 x j) e * colR FQ 169 k.val e| ≤
      (H_Fq_RADN : ℝ) / ((64 * 2 ^ 36 * 2 ^ 169) * 2 ^ 75) := by
  have hn : x.val * 63 + j.val < AT.length := by simp only [AT, List.length_map, List.length_range]; omega
  obtain ⟨hp, h⟩ := H_Fq_rows _ hn
  simp only [AT, List.getElem_map, List.getElem_range] at h
  rw [show (x.val * 63 + j.val) / 63 = x.val by omega, show (x.val * 63 + j.val) % 63 = j.val by omega, H_Fq_A_eq, H_Fq_B_eq] at h
  rw [e0_eq]
  exact hrow_sound _ _ _ 36 169 75 _ _ _ _ _ x.val j.val _ k.val hp h (eI_len x) (pI_len j)
    (by rw [FQ_len]; exact k.isLt) k.isLt (FQ_col k)

theorem H_Fr_A_eq : H_Fr_A = 64 * 2 ^ 36 * 2 ^ 170 := by norm_num [H_Fr_A]
theorem H_Fr_B_eq : H_Fr_B = 2 ^ 74 := by norm_num [H_Fr_B]
theorem FR_len : FR.length = 8 := by decide
theorem FR_col : ∀ k : Fin 8, (FR.getD k.val []).length = 64 := by decide
/-- **H_Fr certified** (radius 2.004e-16 ≤ RADN/(A·B)). -/
theorem H_Fr_sound (x : Fin 8) (j : Fin 63) (k : Fin 8) :
    |tabR H_Fr_WB H_Fr_OFF 8 HP_Fr 74 (x.val * 63 + j.val) k.val -
        ∑ e : Fin 64, cent (W.θ4.toL2W.e0 x j) e * colR FR 170 k.val e| ≤
      (H_Fr_RADN : ℝ) / ((64 * 2 ^ 36 * 2 ^ 170) * 2 ^ 74) := by
  have hn : x.val * 63 + j.val < AT.length := by simp only [AT, List.length_map, List.length_range]; omega
  obtain ⟨hp, h⟩ := H_Fr_rows _ hn
  simp only [AT, List.getElem_map, List.getElem_range] at h
  rw [show (x.val * 63 + j.val) / 63 = x.val by omega, show (x.val * 63 + j.val) % 63 = j.val by omega, H_Fr_A_eq, H_Fr_B_eq] at h
  rw [e0_eq]
  exact hrow_sound _ _ _ 36 170 74 _ _ _ _ _ x.val j.val _ k.val hp h (eI_len x) (pI_len j)
    (by rw [FR_len]; exact k.isLt) k.isLt (FR_col k)

end FiveAxioms.FC.T4
