import FiveAxioms.FC.PChk
import FiveAxioms.FC.RRow

/-! # FC6: real meaning of a certified (x, j) atom: psi1 and nv1 -/

open Finset

namespace FiveAxioms.FC.Tab

open FiveAxioms.X FiveAxioms.FC

/-- norm bracket across the `t` interval (triangle inequality, integer conditions). -/
theorem tri_sound (Q sN SS : ℕ) (lo hi : ℤ) (Y x1 : List ℤ) (nl nh wb : ℤ) (h : chkTri Q sN SS lo hi Y x1 nl nh wb = true)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hY : Y.length = 64) (hx1 : x1.length = 64)
    (t : ℝ) (ht1 : (2 : ℝ) ^ Q / hi ≤ t) (ht2 : t ≤ (2 : ℝ) ^ Q / lo) :
    (nl : ℝ) / 2 ^ Q ≤ X.nrm (fun e => lR Y SS e + t * lR x1 sN e) ∧
      X.nrm (fun e => lR Y SS e + t * lR x1 sN e) ≤ (nh : ℝ) / 2 ^ Q := by
  simp only [chkTri, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨hwb, hW, hnl, h2, h3a, h3b⟩ := h
  set Z := List.zipWith (fun u v => hi * 2 ^ sN * u + 2 ^ (Q + SS) * v) Y x1 with hZ
  have hZl : Z.length = 64 := by simp [hZ, List.length_zipWith, hY, hx1]
  have hP : ∀ n : ℕ, (0 : ℝ) < 2 ^ n := fun n => by positivity
  have hloR : (0 : ℝ) < lo := by exact_mod_cast hlo
  have hhi : (0 : ℤ) < hi := lt_of_lt_of_le hlo hlh
  have hhiR : (0 : ℝ) < hi := by exact_mod_cast hhi
  have hlhR : (lo : ℝ) ≤ hi := by exact_mod_cast hlh
  set tl : ℝ := 2 ^ Q / hi
  set V0 : Fin 64 → ℝ := fun e => lR Y SS e + tl * lR x1 sN e
  have hcent : (fun e => lR Y SS e + t * lR x1 sN e) = fun e => V0 e + (t - tl) * lR x1 sN e :=
    funext fun e => by simp only [V0]; ring
  have hz : ∀ e : Fin 64, ((Z[e.val]'(by omega) : ℤ) : ℝ) =
      (hi : ℝ) * 2 ^ sN * (Y[e.val]'(by omega) : ℝ) + 2 ^ (Q + SS) * (x1[e.val]'(by omega) : ℝ) := by
    intro e; simp only [hZ, List.getElem_zipWith]; push_cast; ring
  have hV0e : ∀ e : Fin 64, V0 e = (Z[e.val]'(by omega) : ℝ) / (hi * 2 ^ (SS + sN)) := by
    intro e
    rw [hz e]; simp only [V0, tl, lR_eq_get Y hY, lR_eq_get x1 hx1]
    rw [pow_add, pow_add]; field_simp
  have hV0 : X.nrm V0 ^ 2 = (dotL Z Z : ℝ) / (hi ^ 2 * 2 ^ (2 * (SS + sN))) := by
    rw [nrm_sq_eq, dotL_fin Z Z hZl hZl]; push_cast; rw [sum_div]
    refine sum_congr rfl fun e _ => ?_
    rw [hV0e, div_pow, mul_pow, ← pow_mul, mul_comm (SS + sN) 2]; ring
  have hWn : X.nrm (lR x1 sN) ^ 2 = (dotL x1 x1 : ℝ) / 2 ^ (2 * sN) := by
    rw [nrm_sq_eq, dotL_self_real x1 hx1]
  have hWR : ((dotL x1 x1 * 2 ^ (2 * Q) : ℤ) : ℝ) ≤ ((wb * wb * 2 ^ (2 * sN) : ℤ) : ℝ) := by exact_mod_cast hW
  push_cast at hWR
  have hwbR : (0 : ℝ) ≤ wb := by exact_mod_cast hwb
  have hWle : X.nrm (lR x1 sN) ≤ (wb : ℝ) / 2 ^ Q := by
    apply le_of_sq_le' (by positivity)
    rw [hWn, div_pow, div_le_div_iff₀ (hP _) (by positivity), ← pow_mul, mul_comm Q 2]; nlinarith [hP (2 * sN), hP (2 * Q)]
  have hδ : |t - tl| ≤ (2 : ℝ) ^ Q * (hi - lo) / (lo * hi) := by
    have e : (2 : ℝ) ^ Q / lo - 2 ^ Q / hi = 2 ^ Q * (hi - lo) / (lo * hi) := by field_simp
    rw [abs_of_nonneg (by linarith), ← e]; linarith
  have hdw : |t - tl| * X.nrm (lR x1 sN) ≤ ((hi - lo) * wb : ℝ) / (lo * hi) := by
    calc |t - tl| * X.nrm (lR x1 sN) ≤ (2 : ℝ) ^ Q * (hi - lo) / (lo * hi) * ((wb : ℝ) / 2 ^ Q) :=
          mul_le_mul hδ hWle (nrm_nonneg' _) (div_nonneg (mul_nonneg (hP Q).le (by linarith)) (by positivity))
      _ = _ := by field_simp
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
  obtain ⟨s1, s2⟩ := nrm_shift V0 (lR x1 sN) (t - tl)
  rw [← hcent] at s1 s2
  constructor <;> linarith

/-- psi1 entry from the two endpoint checks: `|p − (cent x · col)/σ| ≤ r` for every σ in the bracket. -/
theorem psi_sound (Q sx SU SBp : ℕ) (RPs p lo hi : ℤ) (c col : List ℤ) (hc : c.length = 64) (hcol : col.length = 64)
    (hlo : 0 < lo) (hlh : lo ≤ hi)
    (e1 : |p * 1 * 2 ^ ((6 + sx) + SU) * lo - dotL c col * 2 ^ (Q + SBp)| ≤ RPs * 1 * 2 ^ ((6 + sx) + SU) * lo)
    (e2 : |p * 1 * 2 ^ ((6 + sx) + SU) * hi - dotL c col * 2 ^ (Q + SBp)| ≤ RPs * 1 * 2 ^ ((6 + sx) + SU) * hi)
    (σ : ℝ) (hσ1 : (lo : ℝ) / 2 ^ Q ≤ σ) (hσ2 : σ ≤ (hi : ℝ) / 2 ^ Q) :
    |(p : ℝ) / 2 ^ SBp - (∑ e, lR c (6 + sx) e * lR col SU e) / σ| ≤ (RPs : ℝ) / 2 ^ SBp := by
  have hD : (0 : ℤ) < 2 ^ ((6 + sx) + SU) := by positivity
  have k1 := corner_real p 1 _ lo _ RPs SBp Q one_pos hD hlo e1
  have k2 := corner_real p 1 _ hi _ RPs SBp Q one_pos hD (lt_of_lt_of_le hlo hlh) e2
  have hN : (∑ e, lR c (6 + sx) e * lR col SU e) = ((dotL c col : ℤ) : ℝ) / ((1 : ℤ) * (2 ^ ((6 + sx) + SU) : ℤ) : ℝ) := by
    rw [← dotL_real c col hc hcol]; push_cast; ring
  rw [hN]
  have hloR : (0 : ℝ) < (lo : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hlo) (by positivity)
  have := between_endpoints ((p : ℝ) / 2 ^ SBp) 0 _ _ _ _ σ hloR hσ1 hσ2 (by simpa using k1) (by simpa using k2)
  simpa using this

theorem mkY0_length (d1 d2 : ℕ) (CC C1 : List ℤ) (hC : CC.length = 64) (h1 : C1.length = 64) : (mkY0 d1 d2 CC C1).length = 64 := by
  simp [mkY0, List.length_zipWith, hC, h1]

theorem mkY0_lR (d1 d2 : ℕ) (CC C1 : List ℤ) (hC : CC.length = 64) (h1 : C1.length = 64) (sC sc SY : ℕ)
    (e1 : SY = sC + d1) (e2 : SY = sc + d2) (k : Fin 64) :
    lR (mkY0 d1 d2 CC C1) SY k = lR CC sC k - lR C1 sc k := by
  simp only [lR]
  rw [getD_eq _ 0 k.val (by rw [mkY0_length d1 d2 CC C1 hC h1]; exact k.isLt), getD_eq CC 0 k.val (by omega),
    getD_eq C1 0 k.val (by omega)]
  simp only [mkY0, List.getElem_zipWith]; push_cast
  have f1 : (2 : ℝ) ^ SY = 2 ^ sC * 2 ^ d1 := by rw [e1, pow_add]
  have f2 : (2 : ℝ) ^ SY = 2 ^ sc * 2 ^ d2 := by rw [e2, pow_add]
  rw [sub_div]; congr 1
  · rw [f1]; field_simp
  · rw [f2]; field_simp

/-- **(x, j) atom against θ: psi1 and nv1.** -/
theorem prow_sound (vai G1 B1 CC C1 x1 : List ℤ) (WV WO WVT WOT UQ : List (List ℤ))
    (sx sg sb sWv sWo sc Q sN SY SU SBp SBv d1 d2 : ℕ) (RPs RV lo hi nl nh wb pv : ℤ) (pp : List ℤ)
    (hva : vai.length = 64) (hg : G1.length = 64) (hb : B1.length = 64) (hC1 : C1.length = 64)
    (hWV : WV.length = 64) (hWO : WO.length = 64) (hWVT : WVT = transposeL WV) (hWOT : WOT = transposeL WO)
    (hCC : CC = cent64 (matvecL WOT (matvecL WVT B1)))
    (hx1 : x1 = cent64 (matvecL WOT (matvecL WVT (hadL G1 (cent64 vai)))))
    (hY1 : SY = (6 + (sWo + (sWv + sb))) + d1) (hY2 : SY = sc + d2) (hN : sN = 6 + (sWo + (sWv + (sg + (6 + sx)))))
    (hsig : chkSig sx Q (cent64 vai) lo hi = true)
    (hcore : chkPCore Q sx SU SBp sN SY SBv RPs RV UQ lo hi (cent64 vai) (mkY0 d1 d2 CC C1) x1 nl nh wb pv pp = true)
    (xa : Fin 64 → ℝ) (hxa : ∀ e, xa e = lR vai sx e)
    (g b : Fin 64 → ℚ) (hgq : ∀ e, (g e : ℝ) = lR G1 sg e) (hbq : ∀ e, (b e : ℝ) = lR B1 sb e)
    (Wv Wo : Fin 64 → Fin 64 → ℚ) (hWv : Wv = mQ WV sWv) (hWo : Wo = mQ WO sWo) :
    (∀ k (hk : k < UQ.length) (hk' : k < pp.length), (UQ[k]).length = 64 →
      |(pp[k] : ℝ) / 2 ^ SBp - ∑ e, ln0 lnEps xa e * lR UQ[k] SU e| ≤ (RPs : ℝ) / 2 ^ SBp) ∧
    |(pv : ℝ) / 2 ^ SBv - X.nrm (fun e => cent (vm (vm (fun e => (g e : ℝ) * ln0 lnEps xa e + b e) Wv) Wo) e - lR C1 sc e)| ≤
      (RV : ℝ) / 2 ^ SBv := by
  have hcl : (cent64 vai).length = 64 := by rw [cent64_length, hva]
  have hCl : CC.length = 64 := by rw [hCC, cent64_length, matvecL_length, hWOT, transposeL_length]
  have hx1l : x1.length = 64 := by rw [hx1, cent64_length, matvecL_length, hWOT, transposeL_length]
  have hxe : xa = fun e : Fin 64 => (vai[e.val]'(by omega) : ℝ) / 2 ^ sx := funext fun e => by rw [hxa, lR_eq_get vai hva]
  obtain ⟨hlo, hσ1, hσ2⟩ := sig_bracket vai hva sx Q lo hi hsig
  rw [← hxe] at hσ1 hσ2
  have hP : (0 : ℝ) < 2 ^ Q := by positivity
  have hloR : (0 : ℝ) < (lo : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hlo) hP
  have hσ0 : 0 < sig lnEps xa := lt_of_lt_of_le hloR hσ1
  have hlh : lo ≤ hi := by
    have := (div_le_div_iff_of_pos_right hP).1 (le_trans hσ1 hσ2); exact_mod_cast this
  simp only [chkPCore, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcore
  obtain ⟨⟨⟨hpsi, htri⟩, hv1⟩, hv2⟩ := hcore
  refine ⟨?_, ?_⟩
  · intro k hk hk' hlen
    have hz : k < (UQ.zip pp).length := by simp [List.length_zip]; omega
    have hm := hpsi _ (List.getElem_mem hz)
    rw [List.getElem_zip] at hm
    obtain ⟨c1, c2⟩ := hm
    have := psi_sound Q sx SU SBp RPs _ lo hi _ _ hcl hlen hlo hlh c1 c2 _ hσ1 hσ2
    have hsum : ∑ e, ln0 lnEps xa e * lR UQ[k] SU e = (∑ e, lR (cent64 vai) (6 + sx) e * lR UQ[k] SU e) / sig lnEps xa := by
      rw [sum_div]; refine sum_congr rfl fun e _ => ?_
      rw [ln0, cent64_lR vai hva sx e, show lR vai sx = xa from (funext hxa).symm]; ring
    rw [hsum]; exact this
  · have ht1 : (2 : ℝ) ^ Q / hi ≤ 1 / sig lnEps xa := by
      have := one_div_le_one_div_of_le hσ0 hσ2; rwa [one_div_div] at this
    have ht2 : 1 / sig lnEps xa ≤ (2 : ℝ) ^ Q / lo := by
      have := one_div_le_one_div_of_le hloR hσ1; rwa [one_div_div] at this
    have hf : (fun e => cent (vm (vm (fun e => (g e : ℝ) * ln0 lnEps xa e + b e) Wv) Wo) e - lR C1 sc e) =
        fun e => lR (mkY0 d1 d2 CC C1) SY e + (1 / sig lnEps xa) * lR x1 sN e := by
      funext e
      rw [cent_v1]
      have hH : lR (hadL G1 (cent64 vai)) (sg + (6 + sx)) = fun e => (g e : ℝ) * cent xa e := by
        funext a
        rw [hadL_lR G1 _ hg hcl sg (6 + sx) a, ← hgq, cent64_lR vai hva sx a, show lR vai sx = xa from (funext hxa).symm]
      have hW : lR x1 sN e = cent (vm (vm (fun e => (g e : ℝ) * cent xa e) Wv) Wo) e := by
        rw [hx1, hN, hWOT, hWVT, chain_lR _ WV WO (hadL_length G1 _ hg hcl) hWV hWO (sg + (6 + sx)) sWv sWo e, hWv, hWo, hH]
      have hY : lR (mkY0 d1 d2 CC C1) SY e = cent (vm (vm (fun e => (b e : ℝ)) Wv) Wo) e - lR C1 sc e := by
        rw [mkY0_lR d1 d2 CC C1 hCl hC1 (6 + (sWo + (sWv + sb))) sc SY hY1 hY2 e, hCC, hWOT, hWVT,
          chain_lR B1 WV WO hb hWV hWO sb sWv sWo e, hWv, hWo, show lR B1 sb = fun e => (b e : ℝ) from funext fun a => (hbq a).symm]
      rw [hW, hY]; ring
    obtain ⟨n1, n2⟩ := tri_sound Q sN SY lo hi _ x1 nl nh wb htri hlo hlh (mkY0_length d1 d2 CC C1 hCl hC1) hx1l _ ht1 ht2
    rw [← hf] at n1 n2
    have h6aR : (((pv - RV) * 2 ^ Q : ℤ) : ℝ) ≤ ((nl * 2 ^ SBv : ℤ) : ℝ) := by exact_mod_cast hv1
    have h6bR : ((nh * 2 ^ SBv : ℤ) : ℝ) ≤ (((pv + RV) * 2 ^ Q : ℤ) : ℝ) := by exact_mod_cast hv2
    push_cast at h6aR h6bR
    have a1 : ((pv : ℝ) - RV) / 2 ^ SBv ≤ (nl : ℝ) / 2 ^ Q := by rw [div_le_div_iff₀ (by positivity) hP]; linarith
    have a2 : (nh : ℝ) / 2 ^ Q ≤ ((pv : ℝ) + RV) / 2 ^ SBv := by rw [div_le_div_iff₀ hP (by positivity)]; linarith
    have e1 : ((pv : ℝ) - RV) / 2 ^ SBv = (pv : ℝ) / 2 ^ SBv - (RV : ℝ) / 2 ^ SBv := by ring
    have e2 : ((pv : ℝ) + RV) / 2 ^ SBv = (pv : ℝ) / 2 ^ SBv + (RV : ℝ) / 2 ^ SBv := by ring
    rw [abs_le]; constructor <;> linarith

end FiveAxioms.FC.Tab
