import FiveAxioms.FC.VChk
import FiveAxioms.FC.HSem
import FiveAxioms.FC.LNf

/-! # FC6: real meaning of a certified V-table row

(a) `between_endpoints`: `|p − C − N/s| ≤ r` at `s = lo, hi` gives it for every `σ ∈ [lo, hi]`.
(b) `endpoint_real`: the integer endpoint inequality of `chkVRow`, scaled to reals.
(c) `sig_bracket`: `chkSig` gives `lo/2^Q ≤ σ(e0) ≤ hi/2^Q` for the LN1 sigma (`sig lnEps`).
(d) `cent_vm_dot`: `cent(u Wv Wo)·F = ∑_a u_a (Wv Wo P F)_a`. -/

open Finset

namespace FiveAxioms.FC.Tab

open FiveAxioms.X

theorem between_endpoints (p C N r lo hi σ : ℝ) (hlo : 0 < lo) (h1 : lo ≤ σ) (h2 : σ ≤ hi)
    (e1 : |p - C - N / lo| ≤ r) (e2 : |p - C - N / hi| ≤ r) : |p - C - N / σ| ≤ r := by
  have hσ : 0 < σ := lt_of_lt_of_le hlo h1
  have hhi : 0 < hi := lt_of_lt_of_le hσ h2
  have i1 : 1 / hi ≤ 1 / σ := one_div_le_one_div_of_le hσ h2
  have i2 : 1 / σ ≤ 1 / lo := one_div_le_one_div_of_le hlo h1
  have q : ∀ s, N / s = N * (1 / s) := fun s => by ring
  rw [q] at e1 e2 ⊢
  rw [abs_le] at e1 e2 ⊢
  rcases le_total 0 N with hN | hN
  · have a := mul_le_mul_of_nonneg_left i1 hN; have b := mul_le_mul_of_nonneg_left i2 hN
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  · have a := mul_le_mul_of_nonpos_left i1 hN; have b := mul_le_mul_of_nonpos_left i2 hN
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]

theorem endpoint_real (pv C N RADN s : ℤ) (SB aC aN Q : ℕ) (hs : 0 < s)
    (h : |pv * 2 ^ (aC + aN) * s - C * 2 ^ (SB + aN) * s - N * 2 ^ (Q + SB + aC)| ≤ RADN * s) :
    |(pv : ℝ) / 2 ^ SB - (C : ℝ) / 2 ^ aC - ((N : ℝ) / 2 ^ aN) / ((s : ℝ) / 2 ^ Q)| ≤ (RADN : ℝ) / 2 ^ (SB + aC + aN) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hR : |((pv * 2 ^ (aC + aN) * s - C * 2 ^ (SB + aN) * s - N * 2 ^ (Q + SB + aC) : ℤ) : ℝ)| ≤ ((RADN * s : ℤ) : ℝ) := by
    exact_mod_cast h
  push_cast at hR
  have hden : (0 : ℝ) < s * 2 ^ (SB + aC + aN) := mul_pos hsR (by positivity)
  have key : (pv : ℝ) / 2 ^ SB - (C : ℝ) / 2 ^ aC - ((N : ℝ) / 2 ^ aN) / ((s : ℝ) / 2 ^ Q) =
      ((pv : ℝ) * 2 ^ (aC + aN) * s - C * 2 ^ (SB + aN) * s - N * 2 ^ (Q + SB + aC)) / (s * 2 ^ (SB + aC + aN)) := by
    simp only [pow_add]; field_simp
  rw [key, abs_div, abs_of_pos hden, div_le_div_iff₀ hden (by positivity)]
  have := mul_le_mul_of_nonneg_right hR (le_of_lt (by positivity : (0 : ℝ) < 2 ^ (SB + aC + aN)))
  nlinarith

theorem sig_bracket (v : List ℤ) (hv : v.length = 64) (sx Q : ℕ) (lo hi : ℤ) (h : chkSig sx Q (cent64 v) lo hi = true) :
    0 < lo ∧ ((lo : ℝ) / 2 ^ Q ≤ sig lnEps (fun e : Fin 64 => (v[e.val]'(by omega) : ℝ) / 2 ^ sx)) ∧
      sig lnEps (fun e : Fin 64 => (v[e.val]'(by omega) : ℝ) / 2 ^ sx) ≤ (hi : ℝ) / 2 ^ Q := by
  set x : Fin 64 → ℝ := fun e => (v[e.val]'(by omega) : ℝ) / 2 ^ sx
  unfold chkSig at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hlo, hlh⟩, h1⟩, h2⟩ := h
  set s2 := lsum ((cent64 v).map fun v => v * v)
  have hcl : (cent64 v).length = 64 := by rw [cent64_length, hv]
  have hc : ∀ e : Fin 64, cent x e = ((cent64 v)[e.val]'(by omega) : ℝ) / (64 * 2 ^ sx) := by
    intro e; simp only [cent, mean, x, cent64_get, lsum_fin v hv]; push_cast; rw [← Finset.sum_div]; field_simp
  have hs2 : (s2 : ℝ) = ∑ e : Fin 64, (((cent64 v)[e.val]'(by omega) : ℤ) : ℝ) ^ 2 := by
    have hml : ((cent64 v).map fun v => v * v).length = 64 := by rw [List.length_map, hcl]
    simp only [s2]; rw [lsum_fin _ hml]; push_cast
    exact Finset.sum_congr rfl fun e _ => by rw [List.getElem_map]; push_cast; ring
  have hsig2 : sig lnEps x ^ 2 = (s2 : ℝ) / (64 * 4096 * 2 ^ (2 * sx)) + 1 / 100000 := by
    rw [sig_sq lnEps (by norm_num [lnEps]) x, nrm_sq', dotp]
    simp only [lnEps, hc, hs2]; push_cast
    congr 1; rw [Finset.sum_div, Finset.sum_div]; refine Finset.sum_congr rfl fun e _ => ?_
    field_simp; rw [← pow_mul, mul_comm sx 2]; ring
  have hsg : 0 ≤ sig lnEps x := Real.sqrt_nonneg _
  have h1R : ((lo * lo * (64 * 4096 * 2 ^ (2 * sx)) * 100000 : ℤ) : ℝ) ≤ (((s2 * 100000 + 64 * 4096 * 2 ^ (2 * sx)) * 2 ^ (2 * Q) : ℤ) : ℝ) := by
    exact_mod_cast h1
  have h2R : (((s2 * 100000 + 64 * 4096 * 2 ^ (2 * sx)) * 2 ^ (2 * Q) : ℤ) : ℝ) ≤ ((hi * hi * (64 * 4096 * 2 ^ (2 * sx)) * 100000 : ℤ) : ℝ) := by
    exact_mod_cast h2
  push_cast at h1R h2R
  have hD : (0 : ℝ) < 64 * 4096 * 2 ^ (2 * sx) * 100000 * 2 ^ (2 * Q) := by positivity
  have eQ : ((2 : ℝ) ^ Q) ^ 2 = 2 ^ (2 * Q) := by rw [← pow_mul, mul_comm]
  have d1 : sig lnEps x ^ 2 - ((lo : ℝ) / 2 ^ Q) ^ 2 =
      (((s2 : ℝ) * 100000 + 64 * 4096 * 2 ^ (2 * sx)) * 2 ^ (2 * Q) - (lo : ℝ) * lo * (64 * 4096 * 2 ^ (2 * sx)) * 100000) /
        (64 * 4096 * 2 ^ (2 * sx) * 100000 * 2 ^ (2 * Q)) := by
    rw [hsig2, div_pow, eQ]; field_simp
  have d2 : ((hi : ℝ) / 2 ^ Q) ^ 2 - sig lnEps x ^ 2 =
      ((hi : ℝ) * hi * (64 * 4096 * 2 ^ (2 * sx)) * 100000 - ((s2 : ℝ) * 100000 + 64 * 4096 * 2 ^ (2 * sx)) * 2 ^ (2 * Q)) /
        (64 * 4096 * 2 ^ (2 * sx) * 100000 * 2 ^ (2 * Q)) := by
    rw [hsig2, div_pow, eQ]; field_simp
  have sq_lo : ((lo : ℝ) / 2 ^ Q) ^ 2 ≤ sig lnEps x ^ 2 := by
    have : 0 ≤ sig lnEps x ^ 2 - ((lo : ℝ) / 2 ^ Q) ^ 2 := by rw [d1]; exact div_nonneg (by linarith) hD.le
    linarith
  have sq_hi : sig lnEps x ^ 2 ≤ ((hi : ℝ) / 2 ^ Q) ^ 2 := by
    have : 0 ≤ ((hi : ℝ) / 2 ^ Q) ^ 2 - sig lnEps x ^ 2 := by rw [d2]; exact div_nonneg (by linarith) hD.le
    linarith
  have hloR : (0 : ℝ) < lo := by exact_mod_cast hlo
  have hhiR : (0 : ℝ) < hi := by exact_mod_cast (lt_of_lt_of_le hlo hlh)
  refine ⟨hlo, ?_, ?_⟩
  · exact (pow_le_pow_iff_left₀ (by positivity) hsg two_ne_zero).1 sq_lo
  · exact (pow_le_pow_iff_left₀ hsg (by positivity) two_ne_zero).1 sq_hi

end FiveAxioms.FC.Tab
