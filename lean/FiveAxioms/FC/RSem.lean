import FiveAxioms.FC.RChk
import FiveAxioms.FC.Score
import FiveAxioms.FC.VRow

/-! # FC6: real meaning of a certified R atom

`rcore_sound`: a passing `chkRCore`, a σ1 bracket and `cent R1 = Y + t·W` (t = 1/σ1) give
`|nPR − ‖cent R1‖|`, `|sR − σ(R1)|` and `|nRa_k − ln0(R1)·al_k|` within their radii. -/

open Finset

namespace FiveAxioms.FC.Tab

open FiveAxioms.X FiveAxioms.FC

theorem le_of_sq_le' {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  rcases le_total 0 x with hx | hx
  · exact (pow_le_pow_iff_left₀ hx hy two_ne_zero).1 h
  · linarith

/-- triangle inequality across a shift `s·W`. -/
theorem nrm_shift (V W : Fin 64 → ℝ) (s : ℝ) :
    X.nrm V - |s| * X.nrm W ≤ X.nrm (fun e => V e + s * W e) ∧ X.nrm (fun e => V e + s * W e) ≤ X.nrm V + |s| * X.nrm W := by
  have h1 := nrm_add_le' V (fun e => W e * s)
  have h2 := nrm_add_le' (fun e => V e + s * W e) (fun e => W e * (-s))
  rw [nrm_smul] at h1 h2
  have e1 : (fun e => V e + W e * s) = (fun e => V e + s * W e) := funext fun e => by ring
  have e2 : (fun e => V e + s * W e + W e * -s) = V := funext fun e => by ring
  rw [e1] at h1; rw [e2, abs_neg] at h2
  constructor <;> nlinarith [abs_nonneg s, nrm_nonneg' W]

/-- quotient over a box: corners bound every point. -/
theorem quot_corners (p r L L1 L2 S S1 S2 : ℝ) (hS1 : 0 < S1) (hL : min L1 L2 ≤ L ∧ L ≤ max L1 L2) (hS : S1 ≤ S ∧ S ≤ S2)
    (c11 : |p - L1 / S1| ≤ r) (c12 : |p - L1 / S2| ≤ r) (c21 : |p - L2 / S1| ≤ r) (c22 : |p - L2 / S2| ≤ r) :
    |p - L / S| ≤ r := by
  have hS2 : 0 < S2 := lt_of_lt_of_le hS1 (le_trans hS.1 hS.2)
  have hS0 : 0 < S := lt_of_lt_of_le hS1 hS.1
  have k : ∀ Li Sj : ℝ, 0 < Sj → |p - Li / Sj| ≤ r → (p - r) * Sj ≤ Li ∧ Li ≤ (p + r) * Sj := by
    intro Li Sj hSj h
    rw [abs_le] at h
    have a := h.1; have b := h.2
    constructor
    · have : p - r ≤ Li / Sj := by linarith
      rwa [le_div_iff₀ hSj] at this
    · have : Li / Sj ≤ p + r := by linarith
      rwa [div_le_iff₀ hSj] at this
  obtain ⟨a11, b11⟩ := k _ _ hS1 c11; obtain ⟨a12, b12⟩ := k _ _ hS2 c12
  obtain ⟨a21, b21⟩ := k _ _ hS1 c21; obtain ⟨a22, b22⟩ := k _ _ hS2 c22
  have lo : (p - r) * S ≤ L := by
    have hm : (p - r) * S ≤ min L1 L2 := by
      rcases le_total 0 (p - r) with h | h
      · have : (p - r) * S ≤ (p - r) * S2 := mul_le_mul_of_nonneg_left hS.2 h
        exact le_min (by linarith) (by linarith)
      · have : (p - r) * S ≤ (p - r) * S1 := mul_le_mul_of_nonpos_left hS.1 h
        exact le_min (by linarith) (by linarith)
    linarith [hL.1]
  have hi : L ≤ (p + r) * S := by
    have hm : max L1 L2 ≤ (p + r) * S := by
      rcases le_total 0 (p + r) with h | h
      · have : (p + r) * S1 ≤ (p + r) * S := mul_le_mul_of_nonneg_left hS.1 h
        exact max_le (by linarith) (by linarith)
      · have : (p + r) * S2 ≤ (p + r) * S := mul_le_mul_of_nonpos_left hS.2 h
        exact max_le (by linarith) (by linarith)
    linarith [hL.2]
  have u1 : p - r ≤ L / S := by rw [le_div_iff₀ hS0]; linarith
  have u2 : L / S ≤ p + r := by rw [div_le_iff₀ hS0]; linarith
  rw [abs_le]; constructor <;> linarith

/-- integer corner check, real form. -/
theorem corner_real (p h DL s L RA : ℤ) (SBa Q : ℕ) (hh : 0 < h) (hD : 0 < DL) (hs : 0 < s)
    (c : |p * h * DL * s - L * 2 ^ (Q + SBa)| ≤ RA * h * DL * s) :
    |(p : ℝ) / 2 ^ SBa - ((L : ℝ) / (h * DL)) / ((s : ℝ) / 2 ^ Q)| ≤ (RA : ℝ) / 2 ^ SBa := by
  have hR : |((p * h * DL * s - L * 2 ^ (Q + SBa) : ℤ) : ℝ)| ≤ ((RA * h * DL * s : ℤ) : ℝ) := by exact_mod_cast c
  push_cast at hR
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hD' : (0 : ℝ) < DL := by exact_mod_cast hD
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hden : (0 : ℝ) < h * DL * s * 2 ^ SBa := by positivity
  have key : (p : ℝ) / 2 ^ SBa - ((L : ℝ) / (h * DL)) / ((s : ℝ) / 2 ^ Q) =
      ((p : ℝ) * h * DL * s - L * 2 ^ (Q + SBa)) / (h * DL * s * 2 ^ SBa) := by
    rw [pow_add]; field_simp
  rw [key, abs_div, abs_of_pos hden, div_le_div_iff₀ hden (by positivity)]
  have := mul_le_mul_of_nonneg_right hR (le_of_lt (by positivity : (0 : ℝ) < 2 ^ SBa))
  nlinarith

theorem nrm_sq_eq (f : Fin 64 → ℝ) : X.nrm f ^ 2 = ∑ e, f e ^ 2 := by
  rw [X.nrm, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]

theorem dotL_self_real (a : List ℤ) (ha : a.length = 64) (s : ℕ) :
    ((dotL a a : ℤ) : ℝ) / 2 ^ (2 * s) = ∑ e, lR a s e ^ 2 := by
  rw [two_mul, dotL_real a a ha ha s s]; exact sum_congr rfl fun e _ => by ring

/-- σ bracket from a norm bracket (squares compared as integers). -/
theorem sig_of_nrm (R1 : Fin 64 → ℝ) (Q : ℕ) (nl nh sl sh : ℤ) (hnl : 0 ≤ nl) (hsl : 0 < sl) (hslh : sl ≤ sh)
    (h5a : sl * sl * 64 * 100000 ≤ nl * nl * 100000 + 64 * 2 ^ (2 * Q))
    (h5b : nh * nh * 100000 + 64 * 2 ^ (2 * Q) ≤ sh * sh * 64 * 100000)
    (nlo : (nl : ℝ) / 2 ^ Q ≤ X.nrm (cent R1)) (nhi : X.nrm (cent R1) ≤ (nh : ℝ) / 2 ^ Q) :
    (sl : ℝ) / 2 ^ Q ≤ sig lnEps R1 ∧ sig lnEps R1 ≤ (sh : ℝ) / 2 ^ Q := by
  have hsig2 : sig lnEps R1 ^ 2 = X.nrm (cent R1) ^ 2 / 64 + 1 / 100000 := by
    rw [sig_sq lnEps (by norm_num [lnEps]) R1]; norm_num [lnEps]
  have hsg : 0 ≤ sig lnEps R1 := Real.sqrt_nonneg _
  have h5aR : ((sl * sl * 64 * 100000 : ℤ) : ℝ) ≤ ((nl * nl * 100000 + 64 * 2 ^ (2 * Q) : ℤ) : ℝ) := by exact_mod_cast h5a
  have h5bR : ((nh * nh * 100000 + 64 * 2 ^ (2 * Q) : ℤ) : ℝ) ≤ ((sh * sh * 64 * 100000 : ℤ) : ℝ) := by exact_mod_cast h5b
  push_cast at h5aR h5bR
  have hA : (0 : ℝ) < 2 ^ Q := by positivity
  have eQ : ((2 : ℝ) ^ Q) ^ 2 = 2 ^ (2 * Q) := by rw [← pow_mul, mul_comm]
  have hslR : (0 : ℝ) < sl := by exact_mod_cast hsl
  have hshR : (0 : ℝ) < sh := lt_of_lt_of_le hslR (by exact_mod_cast hslh)
  have hn0 : (0 : ℝ) ≤ (nl : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast hnl) hA.le
  have nsq1 : ((nl : ℝ) / 2 ^ Q) ^ 2 ≤ X.nrm (cent R1) ^ 2 := pow_le_pow_left₀ hn0 nlo 2
  have nsq2 : X.nrm (cent R1) ^ 2 ≤ ((nh : ℝ) / 2 ^ Q) ^ 2 := pow_le_pow_left₀ (nrm_nonneg' _) nhi 2
  have hD : (0 : ℝ) < 64 * 100000 * 2 ^ (2 * Q) := by positivity
  have d1 : ((nl : ℝ) / 2 ^ Q) ^ 2 / 64 + 1 / 100000 - ((sl : ℝ) / 2 ^ Q) ^ 2 =
      ((nl : ℝ) * nl * 100000 + 64 * 2 ^ (2 * Q) - sl * sl * 64 * 100000) / (64 * 100000 * 2 ^ (2 * Q)) := by
    rw [div_pow, div_pow, eQ]; field_simp
  have d2 : ((sh : ℝ) / 2 ^ Q) ^ 2 - (((nh : ℝ) / 2 ^ Q) ^ 2 / 64 + 1 / 100000) =
      ((sh : ℝ) * sh * 64 * 100000 - (nh * nh * 100000 + 64 * 2 ^ (2 * Q))) / (64 * 100000 * 2 ^ (2 * Q)) := by
    rw [div_pow, div_pow, eQ]; field_simp
  have q1 : 0 ≤ ((nl : ℝ) / 2 ^ Q) ^ 2 / 64 + 1 / 100000 - ((sl : ℝ) / 2 ^ Q) ^ 2 := by
    rw [d1]; exact div_nonneg (by linarith) hD.le
  have q2 : 0 ≤ ((sh : ℝ) / 2 ^ Q) ^ 2 - (((nh : ℝ) / 2 ^ Q) ^ 2 / 64 + 1 / 100000) := by
    rw [d2]; exact div_nonneg (by linarith) hD.le
  constructor
  · apply le_of_sq_le' hsg; rw [hsig2]; linarith
  · apply le_of_sq_le' (div_nonneg hshR.le hA.le); rw [hsig2]; linarith

/-- **R atom, real form.** -/
theorem rcore_sound (Q sN SS SA SBs SBn SBa : ℕ) (RS RN RA : ℤ) (AL : List (List ℤ)) (lo hi : ℤ) (X0 x1 : List ℤ)
    (nl nh sl sh wb pS pN : ℤ) (pA : List ℤ)
    (h : chkRCore Q sN SS SA SBs SBn SBa RS RN RA AL lo hi X0 x1 nl nh sl sh wb pS pN pA = true)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hX0 : X0.length = 64) (hx1 : x1.length = 64)
    (t : ℝ) (ht1 : (2 : ℝ) ^ Q / hi ≤ t) (ht2 : t ≤ (2 : ℝ) ^ Q / lo)
    (R1 : Fin 64 → ℝ) (hR : ∀ e, cent R1 e = lR X0 SS e + t * lR x1 sN e) :
    |(pN : ℝ) / 2 ^ SBn - X.nrm (cent R1)| ≤ (RN : ℝ) / 2 ^ SBn ∧
    |(pS : ℝ) / 2 ^ SBs - sig lnEps R1| ≤ (RS : ℝ) / 2 ^ SBs ∧
    ∀ k (hk : k < AL.length) (hk' : k < pA.length), (AL[k]).length = 64 →
      |(pA[k] : ℝ) / 2 ^ SBa - ∑ e, ln0 lnEps R1 e * lR AL[k] SA e| ≤ (RA : ℝ) / 2 ^ SBa := by
  simp only [chkRCore, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc] at h
  obtain ⟨hwb, hW, hnl, h2, h3a, h3b, hsl, hslh, h5a, h5b, h6a, h6b, h7a, h7b, hAL⟩ := h
  set Z := List.zipWith (fun u v => hi * 2 ^ sN * u + 2 ^ (Q + SS) * v) X0 x1 with hZ
  have hZl : Z.length = 64 := by simp [hZ, List.length_zipWith, hX0, hx1]
  have hP : ∀ n : ℕ, (0 : ℝ) < 2 ^ n := fun n => by positivity
  have hloR : (0 : ℝ) < lo := by exact_mod_cast hlo
  have hhi : (0 : ℤ) < hi := lt_of_lt_of_le hlo hlh
  have hhiR : (0 : ℝ) < hi := by exact_mod_cast hhi
  have hlhR : (lo : ℝ) ≤ hi := by exact_mod_cast hlh
  set Y := lR X0 SS
  set W := lR x1 sN
  set tl : ℝ := 2 ^ Q / hi
  set V0 : Fin 64 → ℝ := fun e => Y e + tl * W e
  have hcent : cent R1 = fun e => V0 e + (t - tl) * W e := funext fun e => by rw [hR]; simp only [V0]; ring
  -- ‖V0‖² and ‖W‖²
  have hz : ∀ e : Fin 64, ((Z[e.val]'(by omega) : ℤ) : ℝ) =
      (hi : ℝ) * 2 ^ sN * (X0[e.val]'(by omega) : ℝ) + 2 ^ (Q + SS) * (x1[e.val]'(by omega) : ℝ) := by
    intro e; simp only [hZ, List.getElem_zipWith]; push_cast; ring
  have hV0e : ∀ e : Fin 64, V0 e = (Z[e.val]'(by omega) : ℝ) / (hi * 2 ^ (SS + sN)) := by
    intro e
    rw [hz e]; simp only [V0, Y, W, tl, lR_eq_get X0 hX0, lR_eq_get x1 hx1]
    rw [pow_add, pow_add]; field_simp
  have hV0 : X.nrm V0 ^ 2 = (dotL Z Z : ℝ) / (hi ^ 2 * 2 ^ (2 * (SS + sN))) := by
    rw [nrm_sq_eq, dotL_fin Z Z hZl hZl]; push_cast; rw [sum_div]
    refine sum_congr rfl fun e _ => ?_
    rw [hV0e, div_pow, mul_pow, ← pow_mul, mul_comm (SS + sN) 2]; ring
  have hWn : X.nrm W ^ 2 = (dotL x1 x1 : ℝ) / 2 ^ (2 * sN) := by
    rw [nrm_sq_eq, dotL_self_real x1 hx1]
  have hWR : ((dotL x1 x1 * 2 ^ (2 * Q) : ℤ) : ℝ) ≤ ((wb * wb * 2 ^ (2 * sN) : ℤ) : ℝ) := by exact_mod_cast hW
  push_cast at hWR
  have hwbR : (0 : ℝ) ≤ wb := by exact_mod_cast hwb
  have hWle : X.nrm W ≤ (wb : ℝ) / 2 ^ Q := by
    apply le_of_sq_le' (by positivity)
    rw [hWn, div_pow, div_le_div_iff₀ (hP _) (by positivity), ← pow_mul, mul_comm Q 2]; nlinarith [hP (2 * sN), hP (2 * Q)]
  -- the shift |t − tl| ≤ δ
  have hδ : |t - tl| ≤ (2 : ℝ) ^ Q * (hi - lo) / (lo * hi) := by
    have e : (2 : ℝ) ^ Q / lo - 2 ^ Q / hi = 2 ^ Q * (hi - lo) / (lo * hi) := by field_simp
    rw [abs_of_nonneg (by linarith), ← e]; linarith
  have hdw : |t - tl| * X.nrm W ≤ ((hi - lo) * wb : ℝ) / (lo * hi) := by
    calc |t - tl| * X.nrm W ≤ (2 : ℝ) ^ Q * (hi - lo) / (lo * hi) * ((wb : ℝ) / 2 ^ Q) :=
          mul_le_mul hδ hWle (nrm_nonneg' _) (div_nonneg (mul_nonneg (hP Q).le (by linarith)) (by positivity))
      _ = _ := by field_simp
  -- ‖V0‖ brackets from the integer conditions
  have hZn0 : (0 : ℝ) ≤ X.nrm V0 := nrm_nonneg' _
  have h2R : (((nl * lo * hi + 2 ^ Q * ((hi - lo) * wb)) ^ 2 * 2 ^ (2 * (SS + sN)) : ℤ) : ℝ) ≤
      ((dotL Z Z * lo ^ 2 * 2 ^ (2 * Q) : ℤ) : ℝ) := by exact_mod_cast h2
  have h3R : ((dotL Z Z * lo ^ 2 * 2 ^ (2 * Q) : ℤ) : ℝ) ≤
      (((nh * lo * hi - 2 ^ Q * ((hi - lo) * wb)) ^ 2 * 2 ^ (2 * (SS + sN)) : ℤ) : ℝ) := by exact_mod_cast h3b
  have h3aR : (0 : ℝ) ≤ nh * lo * hi - 2 ^ Q * ((hi - lo) * wb) := by exact_mod_cast h3a
  push_cast at h2R h3R
  have hnlR : (0 : ℝ) ≤ nl := by exact_mod_cast hnl
  have hden : (0 : ℝ) < 2 ^ Q * (lo * hi) := by positivity
  have elo : (nl : ℝ) / 2 ^ Q + ((hi - lo) * wb) / (lo * hi) = (nl * lo * hi + 2 ^ Q * ((hi - lo) * wb)) / (2 ^ Q * (lo * hi)) := by
    field_simp
  have ehi : (nh : ℝ) / 2 ^ Q - ((hi - lo) * wb) / (lo * hi) = (nh * lo * hi - 2 ^ Q * ((hi - lo) * wb)) / (2 ^ Q * (lo * hi)) := by
    field_simp
  have hD2 : (0 : ℝ) < 2 ^ (2 * (SS + sN)) := hP _
  have eQ : ((2 : ℝ) ^ Q) ^ 2 = 2 ^ (2 * Q) := by rw [← pow_mul, mul_comm]
  have lowV : (nl : ℝ) / 2 ^ Q + ((hi - lo) * wb) / (lo * hi) ≤ X.nrm V0 := by
    apply le_of_sq_le' hZn0
    rw [hV0, elo, div_pow, div_le_div_iff₀ (by positivity) (by positivity), mul_pow, eQ]
    have : (0 : ℝ) ≤ hi ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h2R this]
  have highV : X.nrm V0 ≤ (nh : ℝ) / 2 ^ Q - ((hi - lo) * wb) / (lo * hi) := by
    rw [ehi]
    apply le_of_sq_le' (div_nonneg h3aR hden.le)
    rw [hV0, div_pow, div_le_div_iff₀ (by positivity) (by positivity), mul_pow, eQ]
    have : (0 : ℝ) ≤ hi ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h3R this]
  -- bracket for ‖cent R1‖
  obtain ⟨s1, s2⟩ := nrm_shift V0 W (t - tl)
  rw [← hcent] at s1 s2
  have nlo : (nl : ℝ) / 2 ^ Q ≤ X.nrm (cent R1) := by linarith
  have nhi : X.nrm (cent R1) ≤ (nh : ℝ) / 2 ^ Q := by linarith
  have h6aR : (((pN - RN) * 2 ^ Q : ℤ) : ℝ) ≤ ((nl * 2 ^ SBn : ℤ) : ℝ) := by exact_mod_cast h6a
  have h6bR : ((nh * 2 ^ SBn : ℤ) : ℝ) ≤ (((pN + RN) * 2 ^ Q : ℤ) : ℝ) := by exact_mod_cast h6b
  push_cast at h6aR h6bR
  refine ⟨?_, ?_, ?_⟩
  · have a1 : ((pN : ℝ) - RN) / 2 ^ SBn ≤ (nl : ℝ) / 2 ^ Q := by rw [div_le_div_iff₀ (hP _) (hP _)]; linarith
    have a2 : (nh : ℝ) / 2 ^ Q ≤ ((pN : ℝ) + RN) / 2 ^ SBn := by rw [div_le_div_iff₀ (hP _) (hP _)]; linarith
    rw [abs_le]; constructor
    · have : (pN : ℝ) / 2 ^ SBn - X.nrm (cent R1) ≥ (pN : ℝ) / 2 ^ SBn - ((pN : ℝ) + RN) / 2 ^ SBn := by linarith
      rw [show (pN : ℝ) / 2 ^ SBn - ((pN : ℝ) + RN) / 2 ^ SBn = -((RN : ℝ) / 2 ^ SBn) by ring] at this; linarith
    · have : (pN : ℝ) / 2 ^ SBn - X.nrm (cent R1) ≤ (pN : ℝ) / 2 ^ SBn - ((pN : ℝ) - RN) / 2 ^ SBn := by linarith
      rw [show (pN : ℝ) / 2 ^ SBn - ((pN : ℝ) - RN) / 2 ^ SBn = (RN : ℝ) / 2 ^ SBn by ring] at this; linarith
  · -- σ(R1)
    obtain ⟨slo, shi⟩ := sig_of_nrm R1 Q nl nh sl sh hnl hsl hslh h5a h5b nlo nhi
    have h7aR : (((pS - RS) * 2 ^ Q : ℤ) : ℝ) ≤ ((sl * 2 ^ SBs : ℤ) : ℝ) := by exact_mod_cast h7a
    have h7bR : ((sh * 2 ^ SBs : ℤ) : ℝ) ≤ (((pS + RS) * 2 ^ Q : ℤ) : ℝ) := by exact_mod_cast h7b
    push_cast at h7aR h7bR
    have a1 : ((pS : ℝ) - RS) / 2 ^ SBs ≤ (sl : ℝ) / 2 ^ Q := by rw [div_le_div_iff₀ (hP _) (hP _)]; linarith
    have a2 : (sh : ℝ) / 2 ^ Q ≤ ((pS : ℝ) + RS) / 2 ^ SBs := by rw [div_le_div_iff₀ (hP _) (hP _)]; linarith
    have e1 : ((pS : ℝ) - RS) / 2 ^ SBs = (pS : ℝ) / 2 ^ SBs - (RS : ℝ) / 2 ^ SBs := by ring
    have e2 : ((pS : ℝ) + RS) / 2 ^ SBs = (pS : ℝ) / 2 ^ SBs + (RS : ℝ) / 2 ^ SBs := by ring
    rw [abs_le]; constructor <;> linarith
  · -- ln0(R1) · al_k
    intro k hk hk' hlen
    have hz : k < (AL.zip pA).length := by simp [List.length_zip]; omega
    have hmem := hAL _ (List.getElem_mem hz)
    have ez : (AL.zip pA)[k] = (AL[k], pA[k]) := List.getElem_zip
    rw [ez] at hmem
    obtain ⟨c1, c2, c3, c4⟩ := hmem
    obtain ⟨slo, shi⟩ := sig_of_nrm R1 Q nl nh sl sh hnl hsl hslh h5a h5b nlo nhi
    have hslR : (0 : ℝ) < sl := by exact_mod_cast hsl
    -- the linear numerator
    set al := AL[k]
    set y := dotL X0 al
    set v := dotL x1 al
    have hL : ∀ τ : ℝ, ∑ e, (Y e + τ * W e) * lR al SA e = (y : ℝ) / 2 ^ (SS + SA) + τ * ((v : ℝ) / 2 ^ (sN + SA)) := by
      intro τ
      rw [dotL_real X0 al hX0 hlen SS SA, dotL_real x1 al hx1 hlen sN SA, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun e _ => by ring
    have hnum : ∑ e, ln0 lnEps R1 e * lR al SA e = (∑ e, (Y e + t * W e) * lR al SA e) / sig lnEps R1 := by
      rw [sum_div]; exact sum_congr rfl fun e _ => by rw [ln0, hR]; ring
    rw [hnum, hL t]
    set DL : ℤ := 2 ^ (SS + sN + SA)
    have hDL : (0 : ℤ) < DL := by positivity
    have eLh : (y : ℝ) / 2 ^ (SS + SA) + tl * ((v : ℝ) / 2 ^ (sN + SA)) =
        ((hi * 2 ^ sN * y + 2 ^ (Q + SS) * v : ℤ) : ℝ) / (hi * DL) := by
      simp only [tl, DL]; push_cast; simp only [pow_add]; field_simp
    have eLl : (y : ℝ) / 2 ^ (SS + SA) + (2 ^ Q / lo) * ((v : ℝ) / 2 ^ (sN + SA)) =
        ((lo * 2 ^ sN * y + 2 ^ (Q + SS) * v : ℤ) : ℝ) / (lo * DL) := by
      simp only [DL]; push_cast; simp only [pow_add]; field_simp
    have hmid : min ((y : ℝ) / 2 ^ (SS + SA) + tl * ((v : ℝ) / 2 ^ (sN + SA)))
          ((y : ℝ) / 2 ^ (SS + SA) + (2 ^ Q / lo) * ((v : ℝ) / 2 ^ (sN + SA))) ≤
          (y : ℝ) / 2 ^ (SS + SA) + t * ((v : ℝ) / 2 ^ (sN + SA)) ∧
        (y : ℝ) / 2 ^ (SS + SA) + t * ((v : ℝ) / 2 ^ (sN + SA)) ≤
          max ((y : ℝ) / 2 ^ (SS + SA) + tl * ((v : ℝ) / 2 ^ (sN + SA)))
            ((y : ℝ) / 2 ^ (SS + SA) + (2 ^ Q / lo) * ((v : ℝ) / 2 ^ (sN + SA))) := by
      rcases le_total 0 ((v : ℝ) / 2 ^ (sN + SA)) with hv | hv
      · have a := mul_le_mul_of_nonneg_right ht1 hv; have b := mul_le_mul_of_nonneg_right ht2 hv
        exact ⟨min_le_of_left_le (by linarith), le_max_of_le_right (by linarith)⟩
      · have a := mul_le_mul_of_nonpos_right ht1 hv; have b := mul_le_mul_of_nonpos_right ht2 hv
        exact ⟨min_le_of_right_le (by linarith), le_max_of_le_left (by linarith)⟩
    rw [eLh, eLl] at hmid
    have k1 := corner_real _ hi DL sl _ RA SBa Q hhi hDL hsl c1
    have k2 := corner_real _ hi DL sh _ RA SBa Q hhi hDL (lt_of_lt_of_le hsl hslh) c2
    have k3 := corner_real _ lo DL sl _ RA SBa Q hlo hDL hsl c3
    have k4 := corner_real _ lo DL sh _ RA SBa Q hlo hDL (lt_of_lt_of_le hsl hslh) c4
    exact quot_corners _ _ _ _ _ _ _ _ (div_pos hslR (hP _)) hmid ⟨slo, shi⟩ k1 k2 k3 k4

end FiveAxioms.FC.Tab
