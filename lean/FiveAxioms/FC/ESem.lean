import FiveAxioms.FC.EAlg
import FiveAxioms.FC.EChk
import FiveAxioms.FC.RRow

/-! # FC6: the nEt2 certificate, real side (generic). -/

open Finset

namespace FiveAxioms.FC.Tab

open FiveAxioms.X FiveAxioms.FC

theorem nrm_ln0_le (x : Fin 64 → ℝ) : X.nrm (ln0 lnEps x) ≤ 8 := by
  have heps : (0 : ℝ) < lnEps := by norm_num [lnEps]
  have hs : 0 < sig lnEps x := by rw [sig]; apply Real.sqrt_pos.2; have := sq_nonneg (X.nrm (cent x)); positivity
  have hge := sig_ge lnEps heps.le (by norm_num) x
  rw [show Real.sqrt ((64 : ℕ) : ℝ) = 8 from sqrt64] at hge
  have e : ln0 lnEps x = fun i => cent x i * (1 / sig lnEps x) := funext fun i => by rw [ln0]; ring
  rw [e, nrm_smul, abs_of_pos (by positivity)]
  rw [mul_one_div, div_le_iff₀ hs]; linarith

/-- `|Σ n_e Δ_e| ≤ 2^-75` for `‖n‖ ≤ 8`, `|Δ_e| ≤ 2^-81`. -/
theorem dot_small (u D : Fin 64 → ℝ) (hu : X.nrm u ≤ 8) (hD : ∀ e, |D e| ≤ 1 / 2 ^ 81) : |∑ e, u e * D e| ≤ 1 / 2 ^ 75 := by
  have hDn : X.nrm D ≤ 8 / 2 ^ 81 := by
    apply le_of_sq_le' (by positivity)
    rw [nrm_sq_eq, div_pow]
    calc ∑ e, D e ^ 2 ≤ ∑ _e : Fin 64, (1 / 2 ^ 81 : ℝ) ^ 2 := sum_le_sum fun e _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hD e) 2
      _ = _ := by simp; norm_num
  have h1 := dotp_le u D; have h2 := dotp_le (fun e => -u e) D
  have e2 : dotp (fun e => -u e) D = -dotp u D := by simp [dotp, sum_neg_distrib]
  have e3 : X.nrm (fun e => -u e) = X.nrm u := by simp [X.nrm]
  rw [e2, e3] at h2
  have hp : X.nrm u * X.nrm D ≤ 8 * (8 / 2 ^ 81) := mul_le_mul hu hDn (nrm_nonneg' _) (by norm_num)
  rw [show (∑ e, u e * D e) = dotp u D from rfl, abs_le]; constructor <;> norm_num at hp ⊢ <;> linarith

variable (θ : L2W 8 63 64) (V : Fin 64 → Fin 16 → ℚ)

/-- `ln0(R1) · Mr_c`. -/
noncomputable def mcol (a b : Fin 8) (i : Fin 63) (c : Fin 64) : ℝ := ∑ e, nA θ a b i e * Mr θ V e c

theorem vEt_mcol (a b : Fin 8) (i : Fin 63) (c : Fin 64) :
    vEt θ V a b i c = mcol θ V a b i c - (∑ a', ∑ i', mcol θ V a' b i' c) / 504 - (∑ a', ∑ b', mcol θ V a' b' i c) / 64 +
      (∑ a', ∑ b', ∑ i', mcol θ V a' b' i' c) / 4032 := by
  have h1 : ∑ e, (∑ a', ∑ i', nA θ a' b i' e) * Mr θ V e c = ∑ a', ∑ i', mcol θ V a' b i' c := by
    simp only [mcol, sum_mul]; rw [sum_comm]; exact sum_congr rfl fun a' _ => sum_comm
  have h2 : ∑ e, (∑ a', ∑ b', nA θ a' b' i e) * Mr θ V e c = ∑ a', ∑ b', mcol θ V a' b' i c := by
    simp only [mcol, sum_mul]; rw [sum_comm]; exact sum_congr rfl fun a' _ => sum_comm
  have h3 : ∑ e, (∑ a', ∑ b', ∑ i', nA θ a' b' i' e) * Mr θ V e c = ∑ a', ∑ b', ∑ i', mcol θ V a' b' i' c := by
    simp only [mcol, sum_mul]; rw [sum_comm]; refine sum_congr rfl fun a' _ => ?_
    rw [sum_comm]; exact sum_congr rfl fun b' _ => sum_comm
  rw [vEt_eq, ← h1, ← h2, ← h3, mcol]
  simp only [nZ, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, div_mul_eq_mul_div, ← sum_div]

theorem avg_err {ι : Type*} (s : Finset ι) (n : ℝ) (hn : (s.card : ℝ) = n) (hpos : 0 < n) (Y m : ι → ℝ) (ε : ℝ)
    (h : ∀ x ∈ s, |Y x - m x| ≤ ε) : |(∑ x ∈ s, Y x) / n - (∑ x ∈ s, m x) / n| ≤ ε := by
  rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  calc |∑ x ∈ s, (Y x - m x)| ≤ ∑ x ∈ s, |Y x - m x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ s, ε := sum_le_sum h
    _ = ε * n := by rw [sum_const, nsmul_eq_mul, hn, mul_comm]

/-- **nEt2 error propagation**: from `|y/2^SBy − ln0(R1)·Mr_c| ≤ ε` at every atom, the exact integer combination `Ẑ` gives
`‖vEt‖` within `32 ε`. -/
theorem vEt_near (yI : Fin 8 → Fin 8 → Fin 63 → Fin 64 → ℤ) (SBy : ℕ) (ε : ℝ)
    (hy : ∀ a b i c, |(yI a b i c : ℝ) / 2 ^ SBy - mcol θ V a b i c| ≤ ε) (a b : Fin 8) (i : Fin 63) (Zh : Fin 64 → ℤ)
    (hZ : ∀ c, Zh c = 4032 * yI a b i c - 8 * ∑ a', ∑ i', yI a' b i' c - 63 * ∑ a', ∑ b', yI a' b' i c +
      ∑ a', ∑ b', ∑ i', yI a' b' i' c) :
    |X.nrm (vEt θ V a b i) - X.nrm (fun c => (Zh c : ℝ) / (4032 * 2 ^ SBy))| ≤ 32 * ε := by
  have hP : (0 : ℝ) < 2 ^ SBy := by positivity
  set Y : Fin 8 → Fin 8 → Fin 63 → Fin 64 → ℝ := fun a b i c => (yI a b i c : ℝ) / 2 ^ SBy
  have hc : ∀ c, |vEt θ V a b i c - (Zh c : ℝ) / (4032 * 2 ^ SBy)| ≤ 4 * ε := by
    intro c
    have eZ : (Zh c : ℝ) / (4032 * 2 ^ SBy) = Y a b i c - (∑ a', ∑ i', Y a' b i' c) / 504 - (∑ a', ∑ b', Y a' b' i c) / 64 +
        (∑ a', ∑ b', ∑ i', Y a' b' i' c) / 4032 := by
      rw [hZ c]; simp only [Y, ← sum_div]; push_cast; field_simp; ring
    rw [vEt_mcol, eZ]
    have k1 := hy a b i c
    have k2 := avg_err (univ ×ˢ univ : Finset (Fin 8 × Fin 63)) 504 (by simp) (by norm_num)
      (fun p => Y p.1 b p.2 c) (fun p => mcol θ V p.1 b p.2 c) ε (fun p _ => hy _ _ _ _)
    have k3 := avg_err (univ ×ˢ univ : Finset (Fin 8 × Fin 8)) 64 (by simp) (by norm_num)
      (fun p => Y p.1 p.2 i c) (fun p => mcol θ V p.1 p.2 i c) ε (fun p _ => hy _ _ _ _)
    have k4 := avg_err (univ ×ˢ (univ ×ˢ univ) : Finset (Fin 8 × Fin 8 × Fin 63)) 4032 (by simp) (by norm_num)
      (fun p => Y p.1 p.2.1 p.2.2 c) (fun p => mcol θ V p.1 p.2.1 p.2.2 c) ε (fun p _ => hy _ _ _ _)
    simp only [sum_product] at k2 k3 k4
    rw [abs_le] at k1 k2 k3 k4 ⊢; constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2, k4.1, k4.2]
  have hε : 0 ≤ ε := le_trans (abs_nonneg _) (hy a b i 0)
  refine le_trans (nrm_sub_ge _ _) ?_
  apply le_of_sq_le' (by positivity)
  rw [nrm_sq_eq]
  calc ∑ c, (vEt θ V a b i c - (Zh c : ℝ) / (4032 * 2 ^ SBy)) ^ 2 ≤ ∑ _c : Fin 64, (4 * ε) ^ 2 := sum_le_sum fun c _ => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hc c) 2
    _ = (32 * ε) ^ 2 := by simp; ring

theorem Mr_alt (e c : Fin 64) : Mr θ V e c = (θ.g2 e : ℝ) * (∑ g, (θ.Wq2 e g : ℝ) * ((θ.g2 c : ℝ) * θ.Wk2 c g -
    ∑ k, (V g k : ℝ) * ∑ f, (V f k : ℝ) * ((θ.g2 c : ℝ) * θ.Wk2 c f))) / 8 := by
  have A : (θ.g2 c : ℝ) * ∑ f, (θ.Wk2 c f : ℝ) * alQ θ e f = (θ.g2 e : ℝ) * (∑ g, (θ.Wq2 e g : ℝ) * ((θ.g2 c : ℝ) * θ.Wk2 c g)) / 8 := by
    simp only [alQ, mul_sum, sum_div]; exact sum_congr rfl fun f _ => by ring
  have B : (θ.g2 c : ℝ) * ∑ f, (θ.Wk2 c f : ℝ) * ∑ k, (∑ g, alQ θ e g * (V g k : ℝ)) * (V f k : ℝ) =
      (θ.g2 e : ℝ) * (∑ g, (θ.Wq2 e g : ℝ) * ∑ k, (V g k : ℝ) * ∑ f, (V f k : ℝ) * ((θ.g2 c : ℝ) * θ.Wk2 c f)) / 8 := by
    simp only [alQ, mul_sum, sum_mul, sum_div]
    refine (sum_congr rfl fun f _ => sum_comm).trans ?_
    refine sum_comm.trans ?_
    refine sum_congr rfl fun g _ => ?_
    refine sum_comm.trans ?_
    exact sum_congr rfl fun k _ => sum_congr rfl fun f _ => by ring
  rw [Mr, mul_sum]
  simp only [mul_sub, sum_sub_distrib]
  rw [← mul_sum, ← mul_sum, A, B]; ring

theorem matvecL_get (M : List (List ℤ)) (v : List ℤ) {n : ℕ} (hv : v.length = n) (i : ℕ) (hi : i < M.length)
    (hr : (M[i]).length = n) : (matvecL M v)[i]'(by simp [matvecL]; exact hi) = ∑ j : Fin n, (M[i])[j.val]'(by omega) * v[j.val]'(by omega) := by
  simp only [matvecL, List.getElem_map]; exact dotL_fin _ _ hr hv

theorem matvecL_getD (M : List (List ℤ)) (v : List ℤ) {n : ℕ} (hv : v.length = n) (i : ℕ) (hi : i < M.length)
    (hr : (M.getD i []).length = n) : (matvecL M v).getD i 0 = ∑ j : Fin n, (M.getD i []).getD j.val 0 * v.getD j.val 0 := by
  rw [getD_eq _ 0 i (by simp [matvecL]; exact hi)]
  simp only [matvecL, List.getElem_map]
  rw [← getD_eq M [] i hi, dotL_fin _ _ hr hv]
  exact sum_congr rfl fun j _ => by rw [getD_eq _ 0 j.val (by omega), getD_eq v 0 j.val (by omega)]

theorem t16_row (VP : List (List ℤ)) (k : Fin 16) : ((t16 VP).getD k.val []) = VP.map fun row => row.getD k.val 0 := by
  rw [getD_eq _ [] k.val (by simp [t16])]; simp [t16]

theorem mtCol_int (G2 : List ℤ) (WQ WK VP : List (List ℤ)) (SPV : ℕ) (hG : G2.length = 64) (hWQ : WQ.length = 64)
    (hWQr : ∀ e : Fin 64, (WQ.getD e.val []).length = 64) (hWKr : ∀ c : Fin 64, (WK.getD c.val []).length = 64)
    (hVP : VP.length = 64) (hVPr : ∀ g : Fin 64, (VP.getD g.val []).length = 16) (c e : Fin 64) :
    (mtCol G2 WQ WK VP SPV c.val).getD e.val 0 = G2.getD e.val 0 * ∑ g : Fin 64, (WQ.getD e.val []).getD g.val 0 *
      (G2.getD c.val 0 * (WK.getD c.val []).getD g.val 0 * 2 ^ SPV - ∑ k : Fin 16, (VP.getD g.val []).getD k.val 0 *
        ∑ f : Fin 64, (VP.getD f.val []).getD k.val 0 * (G2.getD c.val 0 * (WK.getD c.val []).getD f.val 0)) := by
  have hwv : (wvc G2 WK c.val).length = 64 := by rw [wvc, List.length_map, hWKr c]
  have hwve : ∀ f : Fin 64, (wvc G2 WK c.val).getD f.val 0 = G2.getD c.val 0 * (WK.getD c.val []).getD f.val 0 := fun f => by
    rw [getD_eq _ 0 f.val (by omega), getD_eq _ 0 f.val (by rw [hWKr c]; exact f.isLt)]; simp [wvc]
  have ht : (matvecL (t16 VP) (wvc G2 WK c.val)).length = 16 := by simp [matvecL, t16]
  have hte : ∀ k : Fin 16, (matvecL (t16 VP) (wvc G2 WK c.val)).getD k.val 0 =
      ∑ f : Fin 64, (VP.getD f.val []).getD k.val 0 * (G2.getD c.val 0 * (WK.getD c.val []).getD f.val 0) := fun k => by
    rw [matvecL_getD _ _ hwv k.val (by simp [t16]) (by rw [t16_row]; simp [hVP])]
    refine sum_congr rfl fun f _ => ?_
    rw [hwve f, t16_row, getD_eq _ 0 f.val (by simp [hVP]), List.getElem_map, ← getD_eq VP [] f.val (by omega)]
  have hm : (matvecL VP (matvecL (t16 VP) (wvc G2 WK c.val))).length = 64 := by simp [matvecL, hVP]
  have hu : (pvL VP SPV (wvc G2 WK c.val)).length = 64 := by simp [pvL, List.length_zipWith, hwv, hm]
  have hue : ∀ g : Fin 64, (pvL VP SPV (wvc G2 WK c.val)).getD g.val 0 = G2.getD c.val 0 * (WK.getD c.val []).getD g.val 0 * 2 ^ SPV -
      ∑ k : Fin 16, (VP.getD g.val []).getD k.val 0 *
        ∑ f : Fin 64, (VP.getD f.val []).getD k.val 0 * (G2.getD c.val 0 * (WK.getD c.val []).getD f.val 0) := fun g => by
    rw [getD_eq _ 0 g.val (by omega)]
    simp only [pvL, List.getElem_zipWith]
    rw [← getD_eq _ 0 g.val (by omega), ← getD_eq _ 0 g.val (by omega), hwve g,
      matvecL_getD _ _ ht g.val (by omega) (hVPr g)]
    simp only [hte]
  have hq : (matvecL WQ (pvL VP SPV (wvc G2 WK c.val))).length = 64 := by simp [matvecL, hWQ]
  simp only [mtCol]
  rw [getD_eq _ 0 e.val (by rw [hadL_length _ _ hG hq]; exact e.isLt)]
  simp only [hadL, List.getElem_zipWith]
  rw [← getD_eq G2 0 e.val (by omega), ← getD_eq _ 0 e.val (by omega), matvecL_getD _ _ hu e.val (by omega) (hWQr e)]
  simp only [hue]

theorem mtCol_real (G2 : List ℤ) (WQ WK VP : List (List ℤ)) (sg sq sk sv SPV SM : ℕ) (hG : G2.length = 64) (hWQ : WQ.length = 64)
    (hWQr : ∀ e : Fin 64, (WQ.getD e.val []).length = 64) (hWKr : ∀ c : Fin 64, (WK.getD c.val []).length = 64)
    (hVP : VP.length = 64) (hVPr : ∀ g : Fin 64, (VP.getD g.val []).length = 16)
    (hg : ∀ e, θ.g2 e = (G2.getD e.val 0 : ℚ) / 2 ^ sg) (hq : ∀ e g, θ.Wq2 e g = ((WQ.getD e.val []).getD g.val 0 : ℚ) / 2 ^ sq)
    (hk : ∀ c f, θ.Wk2 c f = ((WK.getD c.val []).getD f.val 0 : ℚ) / 2 ^ sk)
    (hV : ∀ g k, V g k = ((VP.getD g.val []).getD k.val 0 : ℚ) / 2 ^ sv)
    (hSPV : SPV = 2 * sv) (hSM : SM = sg + (sq + (sg + sk + SPV)) + 3) (c e : Fin 64) :
    lR (mtCol G2 WQ WK VP SPV c.val) SM e = Mr θ V e c := by
  have hg' : ∀ e, (θ.g2 e : ℝ) = (G2.getD e.val 0 : ℝ) / 2 ^ sg := fun e => by rw [hg]; push_cast; ring
  have hq' : ∀ e g, (θ.Wq2 e g : ℝ) = ((WQ.getD e.val []).getD g.val 0 : ℝ) / 2 ^ sq := fun e g => by rw [hq]; push_cast; ring
  have hk' : ∀ c f, (θ.Wk2 c f : ℝ) = ((WK.getD c.val []).getD f.val 0 : ℝ) / 2 ^ sk := fun c f => by rw [hk]; push_cast; ring
  have hV' : ∀ g k, (V g k : ℝ) = ((VP.getD g.val []).getD k.val 0 : ℝ) / 2 ^ sv := fun g k => by rw [hV]; push_cast; ring
  have i1 : ∀ k : Fin 16, ∑ f, (V f k : ℝ) * ((θ.g2 c : ℝ) * θ.Wk2 c f) =
      (∑ f : Fin 64, ((VP.getD f.val []).getD k.val 0 : ℝ) * ((G2.getD c.val 0 : ℝ) * ((WK.getD c.val []).getD f.val 0 : ℝ))) /
        (2 ^ sv * 2 ^ sg * 2 ^ sk) := fun k => by
    rw [sum_div]; exact sum_congr rfl fun f _ => by rw [hV', hg', hk']; ring
  have i2 : ∀ g : Fin 64, ∑ k, (V g k : ℝ) * ∑ f, (V f k : ℝ) * ((θ.g2 c : ℝ) * θ.Wk2 c f) =
      (∑ k : Fin 16, ((VP.getD g.val []).getD k.val 0 : ℝ) * ∑ f : Fin 64, ((VP.getD f.val []).getD k.val 0 : ℝ) *
        ((G2.getD c.val 0 : ℝ) * ((WK.getD c.val []).getD f.val 0 : ℝ))) / (2 ^ sv * 2 ^ sv * 2 ^ sg * 2 ^ sk) := fun g => by
    rw [sum_div]; exact sum_congr rfl fun k _ => by rw [i1, hV']; ring
  have i3 : ∑ g, (θ.Wq2 e g : ℝ) * ((θ.g2 c : ℝ) * θ.Wk2 c g - ∑ k, (V g k : ℝ) * ∑ f, (V f k : ℝ) * ((θ.g2 c : ℝ) * θ.Wk2 c f)) =
      (∑ g : Fin 64, ((WQ.getD e.val []).getD g.val 0 : ℝ) * ((G2.getD c.val 0 : ℝ) * ((WK.getD c.val []).getD g.val 0 : ℝ) * 2 ^ SPV -
        ∑ k : Fin 16, ((VP.getD g.val []).getD k.val 0 : ℝ) * ∑ f : Fin 64, ((VP.getD f.val []).getD k.val 0 : ℝ) *
          ((G2.getD c.val 0 : ℝ) * ((WK.getD c.val []).getD f.val 0 : ℝ)))) / (2 ^ sq * 2 ^ sg * 2 ^ sk * 2 ^ SPV) := by
    rw [sum_div]; refine sum_congr rfl fun g _ => ?_
    rw [i2, hq', hg', hk', hSPV, two_mul, pow_add]; field_simp
  rw [Mr_alt, i3, lR, mtCol_int G2 WQ WK VP SPV hG hWQ hWQr hWKr hVP hVPr c e, hg' e]
  push_cast
  generalize (∑ g : Fin 64, ((WQ.getD e.val []).getD g.val 0 : ℝ) * ((G2.getD c.val 0 : ℝ) * ((WK.getD c.val []).getD g.val 0 : ℝ) * 2 ^ SPV -
        ∑ k : Fin 16, ((VP.getD g.val []).getD k.val 0 : ℝ) * ∑ f : Fin 64, ((VP.getD f.val []).getD k.val 0 : ℝ) *
          ((G2.getD c.val 0 : ℝ) * ((WK.getD c.val []).getD f.val 0 : ℝ)))) = S
  rw [hSM]; simp only [pow_add]; field_simp; ring

theorem close_aux (m t : ℤ) (s SM : ℕ) (k : 2 * |m * 2 ^ SM - t * 2 ^ s| ≤ 2 ^ SM) :
    |(m : ℝ) / 2 ^ s - (t : ℝ) / 2 ^ SM| ≤ 1 / 2 ^ (s + 1) := by
  have kR : ((2 * |m * 2 ^ SM - t * 2 ^ s| : ℤ) : ℝ) ≤ ((2 ^ SM : ℤ) : ℝ) := by exact_mod_cast k
  push_cast at kR
  rw [pow_succ]
  generalize hA : (2 : ℝ) ^ s = A at kR ⊢
  generalize hB : (2 : ℝ) ^ SM = B at kR ⊢
  have hA0 : 0 < A := by rw [← hA]; positivity
  have hB0 : 0 < B := by rw [← hB]; positivity
  have kX := abs_le.mp (show |2 * ((m : ℝ) * B - t * A)| ≤ B by rw [abs_mul, abs_two]; exact kR)
  have key : (m : ℝ) / A - t / B = ((m : ℝ) * B - t * A) / (A * B) := by field_simp
  rw [key, abs_le]
  constructor
  · rw [le_div_iff₀ (mul_pos hA0 hB0), show -(1 / (A * 2)) * (A * B) = -(B / 2) by field_simp]; linarith [kX.1]
  · rw [div_le_iff₀ (mul_pos hA0 hB0), show 1 / (A * 2) * (A * B) = B / 2 by field_simp]; linarith [kX.2]

theorem mt_close (G2 : List ℤ) (WQ WK VP MT : List (List ℤ)) (SPV SM : ℕ) (c : Fin 64)
    (h : chkMTc G2 WQ WK VP SPV SM 80 MT c.val = true) (e : Fin 64) :
    |lR (MT.getD c.val []) 80 e - lR (mtCol G2 WQ WK VP SPV c.val) SM e| ≤ 1 / 2 ^ 81 := by
  simp only [chkMTc, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact close_aux _ _ 80 SM (h.2 e.val e.isLt)

theorem y_mcol (MT : List (List ℤ)) (c : Fin 64) (hM : ∀ e, |lR (MT.getD c.val []) 80 e - Mr θ V e c| ≤ 1 / 2 ^ 81)
    (a b : Fin 8) (i : Fin 63) (y : ℝ) (ρ : ℝ) (h : |y - ∑ e, nA θ a b i e * lR (MT.getD c.val []) 80 e| ≤ ρ) :
    |y - mcol θ V a b i c| ≤ ρ + 1 / 2 ^ 75 := by
  have hd := dot_small (nA θ a b i) (fun e => lR (MT.getD c.val []) 80 e - Mr θ V e c) (nrm_ln0_le _) hM
  have e : mcol θ V a b i c = ∑ e, nA θ a b i e * lR (MT.getD c.val []) 80 e -
      ∑ e, nA θ a b i e * (lR (MT.getD c.val []) 80 e - Mr θ V e c) := by
    simp only [mcol, mul_sub, sum_sub_distrib]; ring
  rw [e]
  calc |y - (∑ e, nA θ a b i e * lR (MT.getD c.val []) 80 e - ∑ e, nA θ a b i e * (lR (MT.getD c.val []) 80 e - Mr θ V e c))|
      ≤ |y - ∑ e, nA θ a b i e * lR (MT.getD c.val []) 80 e| + |∑ e, nA θ a b i e * (lR (MT.getD c.val []) 80 e - Mr θ V e c)| := by
        rw [sub_sub_eq_add_sub, add_sub_right_comm]; exact abs_add_le _ _
    _ ≤ ρ + 1 / 2 ^ 75 := add_le_add h hd

theorem sumL_length (Ls : List (List ℤ)) (h : ∀ l ∈ Ls, 64 ≤ l.length) : (sumL Ls).length = 64 := by
  induction Ls with
  | nil => simp [sumL]
  | cons l Ls ih =>
    have e : sumL (l :: Ls) = List.zipWith (· + ·) l (sumL Ls) := rfl
    rw [e, List.length_zipWith, ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')]
    have := h l List.mem_cons_self; omega

theorem sumL_getD (Ls : List (List ℤ)) (h : ∀ l ∈ Ls, 64 ≤ l.length) (c : ℕ) (hc : c < 64) :
    (sumL Ls).getD c 0 = (Ls.map fun l => l.getD c 0).sum := by
  induction Ls with
  | nil =>
    show (List.replicate 64 (0 : ℤ)).getD c 0 = ([] : List ℤ).sum
    rw [getD_eq _ 0 c (by rw [List.length_replicate]; exact hc), List.getElem_replicate, List.sum_nil]
  | cons l Ls ih =>
    have h' : ∀ l' ∈ Ls, 64 ≤ l'.length := fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    have e : sumL (l :: Ls) = List.zipWith (· + ·) l (sumL Ls) := rfl
    have hl := h l List.mem_cons_self
    have hs := sumL_length Ls h'
    rw [e, List.map_cons, List.sum_cons, ← ih h', getD_eq _ 0 c (by rw [List.length_zipWith, hs]; omega), List.getElem_zipWith,
      getD_eq l 0 c (by omega), getD_eq _ 0 c (by omega)]

theorem range_sum (n : ℕ) (f : ℕ → ℤ) : ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]; simp

theorem yE_length (WB : ℕ) (OFF : ℤ) (E : List ℕ) (n : ℕ) : (yE WB OFF E n).length = 64 := by
  simp [yE, unpk_length]

theorem sumL_range (n : ℕ) (F : ℕ → List ℤ) (hF : ∀ k < n, (F k).length = 64) (c : ℕ) (hc : c < 64) :
    (sumL ((List.range n).map F)).getD c 0 = ∑ k : Fin n, (F k.val).getD c 0 := by
  rw [sumL_getD _ (fun l hl => by obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl; rw [hF k (List.mem_range.1 hk)]) c hc, List.map_map]
  exact range_sum n _

theorem sumL_range_length (n : ℕ) (F : ℕ → List ℤ) (hF : ∀ k < n, (F k).length = 64) : (sumL ((List.range n).map F)).length = 64 :=
  sumL_length _ fun l hl => by obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl; rw [hF k (List.mem_range.1 hk)]

/-- the stored sums, as sums of the certified `y` records. -/
theorem sums_sound (WB : ℕ) (OFF : ℤ) (E : List ℕ) (Sab Sb Si : List (List ℤ)) (Sa : List ℤ)
    (hab : ∀ a b : Fin 8, chkSab WB OFF E Sab a.val b.val = true) (hb : ∀ b : Fin 8, chkSb Sab Sb b.val = true)
    (hi : ∀ i : Fin 63, chkSi WB OFF E Si i.val = true) (ha : chkSa Sb Sa = true) (c : Fin 64) :
    (∀ b : Fin 8, (Sb.getD b.val []).getD c.val 0 = ∑ a : Fin 8, ∑ i : Fin 63, (yE WB OFF E (504 * a.val + 63 * b.val + i.val)).getD c.val 0) ∧
    (∀ i : Fin 63, (Si.getD i.val []).getD c.val 0 = ∑ a : Fin 8, ∑ b : Fin 8, (yE WB OFF E (504 * a.val + 63 * b.val + i.val)).getD c.val 0) ∧
    Sa.getD c.val 0 = ∑ a : Fin 8, ∑ b : Fin 8, ∑ i : Fin 63, (yE WB OFF E (504 * a.val + 63 * b.val + i.val)).getD c.val 0 := by
  have hY := yE_length WB OFF E
  have hab' : ∀ a b : Fin 8, Sab.getD (8 * a.val + b.val) [] = sumL ((List.range 63).map fun i => yE WB OFF E (504 * a.val + 63 * b.val + i)) :=
    fun a b => by have := hab a b; simp only [chkSab, beq_iff_eq] at this; exact this
  have habl : ∀ a b : Fin 8, (Sab.getD (8 * a.val + b.val) []).length = 64 := fun a b => by
    rw [hab' a b]; exact sumL_range_length _ _ fun _ _ => hY _
  have habc : ∀ a b : Fin 8, (Sab.getD (8 * a.val + b.val) []).getD c.val 0 =
      ∑ i : Fin 63, (yE WB OFF E (504 * a.val + 63 * b.val + i.val)).getD c.val 0 := fun a b => by
    rw [hab' a b, sumL_range 63 _ (fun _ _ => hY _) c.val c.isLt]
  have hbc : ∀ b : Fin 8, (Sb.getD b.val []).getD c.val 0 = ∑ a : Fin 8, ∑ i : Fin 63, (yE WB OFF E (504 * a.val + 63 * b.val + i.val)).getD c.val 0 := by
    intro b
    have := hb b; simp only [chkSb, beq_iff_eq] at this
    rw [this, sumL_range 8 (fun a => Sab.getD (8 * a + b.val) []) (fun a ha8 => habl ⟨a, ha8⟩ b) c.val c.isLt]
    exact sum_congr rfl fun a _ => habc a b
  refine ⟨hbc, ?_, ?_⟩
  · intro i
    have := hi i; simp only [chkSi, beq_iff_eq] at this
    rw [this, sumL_range 8 _ (fun a _ => sumL_range_length _ _ fun _ _ => hY _) c.val c.isLt]
    exact sum_congr rfl fun a _ => sumL_range 8 _ (fun _ _ => hY _) c.val c.isLt
  · simp only [chkSa, beq_iff_eq] at ha
    have hbl : ∀ b < 8, (Sb.getD b []).length = 64 := fun b hb8 => by
      have := hb ⟨b, hb8⟩; simp only [chkSb, beq_iff_eq] at this
      rw [this]; exact sumL_range_length _ _ fun a ha8 => habl ⟨a, ha8⟩ ⟨b, hb8⟩
    rw [ha, sumL_range 8 _ hbl c.val c.isLt]
    simp only [hbc]
    rw [sum_comm]

theorem zHat_length (Sb Si : List (List ℤ)) (Sa y : List ℤ) (b i : ℕ) : (zHat Sb Si Sa y b i).length = 64 := by simp [zHat]

set_option linter.constructorNameAsVariable false in
/-- **pass 2**: the integer bracket of `‖Ẑ‖` and the frozen radius give the nEt2 bound for any `v` within `32 ε` of `Ẑ`. -/
theorem e2_sound (Q SBy SBe : ℕ) (RE RY : ℤ) (Sb Si : List (List ℤ)) (Sa y : List ℤ) (b i : ℕ) (nzl nzh pE : ℤ)
    (h : chkE2 Q SBy SBe RE RY Sb Si Sa y b i nzl nzh pE = true) (v : Fin 64 → ℝ)
    (hv : |X.nrm v - X.nrm (fun c : Fin 64 => ((zHat Sb Si Sa y b i).getD c.val 0 : ℝ) / (4032 * 2 ^ SBy))| ≤
      32 * ((RY : ℝ) / 2 ^ SBy + 1 / 2 ^ 75)) :
    |(pE : ℝ) / 2 ^ SBe - X.nrm v| ≤ (RE : ℝ) / 2 ^ SBe := by
  simp only [chkE2, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨h0, h0', h1, h2, h3, h4⟩ := h
  set Z := zHat Sb Si Sa y b i
  set w : Fin 64 → ℝ := fun c => ((Z.getD c.val 0 : ℤ) : ℝ) / (4032 * 2 ^ SBy)
  have hZl : Z.length = 64 := zHat_length _ _ _ _ _ _
  have hP : ∀ n : ℕ, (0 : ℝ) < 2 ^ n := fun n => by positivity
  have hw2 : X.nrm w ^ 2 = (dotL Z Z : ℝ) / (4032 ^ 2 * 2 ^ (2 * SBy)) := by
    rw [nrm_sq_eq, dotL_fin Z Z hZl hZl]; push_cast; rw [sum_div]
    refine sum_congr rfl fun c _ => ?_
    simp only [w, getD_eq Z 0 c.val (by omega)]
    rw [div_pow, mul_pow, ← pow_mul, mul_comm SBy 2]; ring
  have h1R : ((nzl ^ 2 * (4032 ^ 2 * 2 ^ (2 * SBy)) : ℤ) : ℝ) ≤ ((dotL Z Z * 2 ^ (2 * Q) : ℤ) : ℝ) := by exact_mod_cast h1
  have h2R : ((dotL Z Z * 2 ^ (2 * Q) : ℤ) : ℝ) ≤ ((nzh ^ 2 * (4032 ^ 2 * 2 ^ (2 * SBy)) : ℤ) : ℝ) := by exact_mod_cast h2
  push_cast at h1R h2R
  have eQ : ((2 : ℝ) ^ Q) ^ 2 = 2 ^ (2 * Q) := by rw [← pow_mul, mul_comm]
  have hl : (nzl : ℝ) / 2 ^ Q ≤ X.nrm w := by
    apply le_of_sq_le' (nrm_nonneg' _)
    rw [hw2, div_pow, eQ, div_le_div_iff₀ (hP _) (by positivity)]; linarith
  have hh : X.nrm w ≤ (nzh : ℝ) / 2 ^ Q := by
    have : (0 : ℝ) ≤ nzh := by exact_mod_cast h0'
    apply le_of_sq_le' (by positivity)
    rw [hw2, div_pow, eQ, div_le_div_iff₀ (by positivity) (hP _)]; linarith
  have h3R : ((pE : ℝ) - RE) * 2 ^ (Q + SBy + 75) ≤ (nzl : ℝ) * 2 ^ (SBe + SBy + 75) - 32 * ((RY : ℝ) * 2 ^ 75 + 2 ^ SBy) * 2 ^ (SBe + Q) := by
    exact_mod_cast h3
  have h4R : (nzh : ℝ) * 2 ^ (SBe + SBy + 75) + 32 * ((RY : ℝ) * 2 ^ 75 + 2 ^ SBy) * 2 ^ (SBe + Q) ≤ ((pE : ℝ) + RE) * 2 ^ (Q + SBy + 75) := by
    exact_mod_cast h4
  simp only [pow_add] at h3R h4R hv
  have hT0 : (0 : ℝ) < 2 ^ 75 := by positivity
  generalize (2 : ℝ) ^ 75 = T at h3R h4R hv hT0
  have hQ0 := hP Q; have hS0 := hP SBy; have hE0 := hP SBe
  generalize (2 : ℝ) ^ Q = A at h3R h4R hl hh hQ0
  generalize (2 : ℝ) ^ SBy = B at h3R h4R hv hS0
  generalize (2 : ℝ) ^ SBe = C at h3R h4R hE0 ⊢
  set ε : ℝ := 32 * ((RY : ℝ) / B + 1 / T)
  have a1 : ((pE : ℝ) - RE) / C ≤ (nzl : ℝ) / A - ε := by
    rw [div_le_iff₀ hE0]
    have k : ((nzl : ℝ) / A - ε) * C * (A * B * T) = nzl * (C * B * T) - 32 * (RY * T + B) * (C * A) := by
      simp only [ε]; field_simp
    have hABT : 0 < A * B * T := by positivity
    nlinarith [k, h3R]
  have a2 : (nzh : ℝ) / A + ε ≤ ((pE : ℝ) + RE) / C := by
    rw [le_div_iff₀ hE0]
    have k : ((nzh : ℝ) / A + ε) * C * (A * B * T) = nzh * (C * B * T) + 32 * (RY * T + B) * (C * A) := by
      simp only [ε]; field_simp
    have hABT : 0 < A * B * T := by positivity
    nlinarith [k, h4R]
  rw [abs_le] at hv ⊢
  have e1 : ((pE : ℝ) - RE) / C = (pE : ℝ) / C - (RE : ℝ) / C := by ring
  have e2 : ((pE : ℝ) + RE) / C = (pE : ℝ) / C + (RE : ℝ) / C := by ring
  constructor <;> linarith [hv.1, hv.2]

/-- **nEt2, generic assembly.** -/
theorem etab_generic (EP E2P : List ℕ) (WB WB2 : ℕ) (OFF OFF2 : ℤ) (Sab Sb Si : List (List ℤ)) (Sa : List ℤ)
    (Q SBy SBe : ℕ) (RE RY : ℤ)
    (hy : ∀ (a b : Fin 8) (i : Fin 63) (c : Fin 64),
      |((yE WB OFF EP (504 * a.val + 63 * b.val + i.val)).getD c.val 0 : ℝ) / 2 ^ SBy - mcol θ V a b i c| ≤ (RY : ℝ) / 2 ^ SBy + 1 / 2 ^ 75)
    (hab : ∀ a b : Fin 8, chkSab WB OFF EP Sab a.val b.val = true) (hb : ∀ b : Fin 8, chkSb Sab Sb b.val = true)
    (hi : ∀ i : Fin 63, chkSi WB OFF EP Si i.val = true) (ha : chkSa Sb Sa = true)
    (hz : ∀ (a b : Fin 8) (i : Fin 63), chkE2 Q SBy SBe RE RY Sb Si Sa (yE WB OFF EP (504 * a.val + 63 * b.val + i.val)) b.val i.val
      ((unpk WB2 OFF2 3 (E2P.getD (504 * a.val + 63 * b.val + i.val) 0)).getD 0 0)
      ((unpk WB2 OFF2 3 (E2P.getD (504 * a.val + 63 * b.val + i.val) 0)).getD 1 0)
      ((unpk WB2 OFF2 3 (E2P.getD (504 * a.val + 63 * b.val + i.val) 0)).getD 2 0) = true)
    (a b : Fin 8) (i : Fin 63) :
    |((unpk WB2 OFF2 3 (E2P.getD (504 * a.val + 63 * b.val + i.val) 0)).getD 2 0 : ℝ) / 2 ^ SBe - X.nrm (vEt θ V a b i)| ≤
      (RE : ℝ) / 2 ^ SBe := by
  set yI : Fin 8 → Fin 8 → Fin 63 → Fin 64 → ℤ := fun a b i c => (yE WB OFF EP (504 * a.val + 63 * b.val + i.val)).getD c.val 0
  refine e2_sound Q SBy SBe RE RY Sb Si Sa _ b.val i.val _ _ _ (hz a b i) _ ?_
  refine vEt_near θ V yI SBy _ (fun a b i c => hy a b i c) a b i _ fun c => ?_
  obtain ⟨s1, s2, s3⟩ := sums_sound WB OFF EP Sab Sb Si Sa hab hb hi ha c
  rw [getD_eq _ 0 c.val (by rw [zHat_length]; exact c.isLt)]
  simp only [zHat, List.getElem_map, List.getElem_range]
  rw [s1 b, s2 i, s3]

end FiveAxioms.FC.Tab
