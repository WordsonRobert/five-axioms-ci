import FiveAxioms.FC.RSem

/-! # FC6: R atoms against θ — linear decomposition of `cent R1`, chunk assembly, `rrow_sound` -/

open Finset

namespace FiveAxioms.FC.Tab

open FiveAxioms.X FiveAxioms.FC

theorem transposeL_length (M : List (List ℤ)) : (transposeL M).length = 64 := by simp [transposeL]

theorem transposeL_row (M : List (List ℤ)) (hM : M.length = 64) (c : Fin 64) :
    (transposeL M).getD c.val [] = M.map fun row => row.getD c.val 0 := by
  rw [getD_eq _ [] c.val (by rw [transposeL_length]; exact c.isLt)]; simp [transposeL]

theorem mQ_transposeL (M : List (List ℤ)) (hM : M.length = 64) (t : ℕ) (c a : Fin 64) :
    mQ (transposeL M) t c a = mQ M t a c := by
  simp only [mQ]; rw [transposeL_row M hM c, getD_eq _ 0 a.val (by simp [hM]), getD_eq M [] a.val (by omega)]; simp

theorem matvecT_lR (M : List (List ℤ)) (v : List ℤ) (hM : M.length = 64) (hv : v.length = 64) (s t : ℕ) (c : Fin 64) :
    lR (matvecL (transposeL M) v) (t + s) c = vm (lR v s) (mQ M t) c := by
  have hr : ∀ a : Fin 64, ((transposeL M).getD a.val []).length = 64 := fun a => by rw [transposeL_row M hM a]; simp [hM]
  rw [matvec_lR _ v (transposeL_length M) hr hv t s c, vm]
  exact sum_congr rfl fun a _ => by rw [mQ_transposeL M hM]; ring

theorem matvecL_length' (M : List (List ℤ)) (c : List ℤ) : (matvecL (transposeL M) c).length = 64 := by
  rw [matvecL_length, transposeL_length]

theorem cent_lin (α : ℝ) (f h : Fin 64 → ℝ) : cent (fun e => α * f e + h e) = fun e => α * cent f e + cent h e := by
  funext e; simp only [cent, mean]; rw [sum_add_distrib, ← mul_sum]; ring

theorem vm_lin (α : ℝ) (f h : Fin 64 → ℝ) (M : Fin 64 → Fin 64 → ℚ) :
    vm (fun e => α * f e + h e) M = fun c => α * vm f M c + vm h M c := by
  funext c; simp only [vm]; rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring

/-- `cent(v1) = (1/σ)·cent(vm(vm(g ⊙ cent x) Wv) Wo) + cent(vm(vm b Wv) Wo)`. -/
theorem cent_v1 (x : Fin 64 → ℝ) (g b : Fin 64 → ℚ) (Wv Wo : Fin 64 → Fin 64 → ℚ) :
    cent (vm (vm (fun e => (g e : ℝ) * ln0 lnEps x e + b e) Wv) Wo) =
      fun e => (1 / sig lnEps x) * cent (vm (vm (fun e => (g e : ℝ) * cent x e) Wv) Wo) e +
        cent (vm (vm (fun e => (b e : ℝ)) Wv) Wo) e := by
  have hu : (fun e => (g e : ℝ) * ln0 lnEps x e + b e) = fun e => (1 / sig lnEps x) * ((g e : ℝ) * cent x e) + b e :=
    funext fun e => by simp only [ln0]; ring
  rw [hu, vm_lin, vm_lin, cent_lin]

theorem chkRAtoms_sound (Q sx sN SS SA SBs SBn SBa dE dC : ℕ) (RS RN RA : ℤ) (AL : List (List ℤ)) (CC : List ℤ)
    (vec : ℕ → ℕ → List ℤ) (S : List (ℤ × ℤ)) (NX : List ℕ) (WBx : ℕ) (OFFx : ℤ) (WB : ℕ) (OFF : ℤ)
    (xs : List (ℕ × ℕ × ℕ)) (P : List ℕ)
    (h : chkRAtoms Q sx sN SS SA SBs SBn SBa dE dC RS RN RA AL CC vec S NX WBx OFFx WB OFF xs P = true) (t : ℕ) (ht : t < xs.length) :
    ∃ hP : t < P.length,
      chkSig sx Q (cent64 (vec xs[t].1 (xs[t].2.2 - 1))) (S.getD (xs[t].1 * 63 + (xs[t].2.2 - 1)) (0, 0)).1
        (S.getD (xs[t].1 * 63 + (xs[t].2.2 - 1)) (0, 0)).2 = true ∧
      chkRCore Q sN SS SA SBs SBn SBa RS RN RA AL (S.getD (xs[t].1 * 63 + (xs[t].2.2 - 1)) (0, 0)).1
        (S.getD (xs[t].1 * 63 + (xs[t].2.2 - 1)) (0, 0)).2 (mkX0 dE dC CC (vec xs[t].2.1 xs[t].2.2))
        (unpk WBx OFFx 64 (NX.getD (xs[t].1 * 63 + (xs[t].2.2 - 1)) 0))
        ((unpk WB OFF 23 P[t]).getD 0 0) ((unpk WB OFF 23 P[t]).getD 1 0) ((unpk WB OFF 23 P[t]).getD 2 0)
        ((unpk WB OFF 23 P[t]).getD 3 0) ((unpk WB OFF 23 P[t]).getD 4 0) ((unpk WB OFF 23 P[t]).getD 5 0)
        ((unpk WB OFF 23 P[t]).getD 6 0) ((unpk WB OFF 23 P[t]).drop 7) = true := by
  unfold chkRAtoms at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  have hP : t < P.length := h.1 ▸ ht
  refine ⟨hP, ?_⟩
  have hz : t < (xs.zip P).length := by simp [List.length_zip]; omega
  have := h.2 _ (List.getElem_mem hz)
  have e : (xs.zip P)[t] = (xs[t], P[t]) := List.getElem_zip
  rw [e] at this
  simpa only [Bool.and_eq_true] using this

theorem cent_add' (f h : Fin 64 → ℝ) : cent (fun e => f e + h e) = fun e => cent f e + cent h e := by
  have := cent_lin 1 f h; simp only [one_mul] at this; exact this

theorem mkX0_length (dE dC : ℕ) (CC e : List ℤ) (hC : CC.length = 64) (he : e.length = 64) : (mkX0 dE dC CC e).length = 64 := by
  simp [mkX0, List.length_zipWith, cent64_length, hC, he]

theorem mkX0_lR (dE dC : ℕ) (CC e : List ℤ) (hC : CC.length = 64) (he : e.length = 64) (sE sC SS : ℕ)
    (h1 : SS = sE + dE) (h2 : SS = sC + dC) (k : Fin 64) :
    lR (mkX0 dE dC CC e) SS k = lR (cent64 e) sE k + lR CC sC k := by
  simp only [lR]
  rw [getD_eq _ 0 k.val (by rw [mkX0_length dE dC CC e hC he]; exact k.isLt), getD_eq _ 0 k.val (by rw [cent64_length]; omega),
    getD_eq CC 0 k.val (by omega)]
  simp only [mkX0, List.getElem_zipWith]; push_cast
  have e1 : (2 : ℝ) ^ SS = 2 ^ sE * 2 ^ dE := by rw [h1, pow_add]
  have e2 : (2 : ℝ) ^ SS = 2 ^ sC * 2 ^ dC := by rw [h2, pow_add]
  rw [add_div]; congr 1
  · rw [e1]; field_simp
  · rw [e2]; field_simp

/-- `lR (cent64 ((M2ᵀ (M1ᵀ v)))) = cent(vm (vm (lR v) M1) M2)` at the composed scale. -/
theorem chain_lR (v : List ℤ) (WV WO : List (List ℤ)) (hv : v.length = 64) (hWV : WV.length = 64) (hWO : WO.length = 64)
    (s sWv sWo : ℕ) (k : Fin 64) :
    lR (cent64 (matvecL (transposeL WO) (matvecL (transposeL WV) v))) (6 + (sWo + (sWv + s))) k =
      cent (vm (vm (lR v s) (mQ WV sWv)) (mQ WO sWo)) k := by
  rw [cent64_lR _ (matvecL_length' WO _) _ k]
  congr 1; funext c
  rw [matvecT_lR WO _ hWO (matvecL_length' WV v) (sWv + s) sWo c]
  congr 1; funext a
  exact matvecT_lR WV v hWV hv s sWv a

/-- **R atom against θ.** -/
theorem rrow_sound (vai vbj G1 B1 CC x1 : List ℤ) (WV WO WVT WOT AL : List (List ℤ))
    (sx sg sb sWv sWo Q sN SS SA SBs SBn SBa dE dC : ℕ) (RS RN RA lo hi nl nh sl sh wb pS pN : ℤ) (pA : List ℤ)
    (hva : vai.length = 64) (hvb : vbj.length = 64) (hg : G1.length = 64) (hb : B1.length = 64)
    (hWV : WV.length = 64) (hWO : WO.length = 64) (hWVT : WVT = transposeL WV) (hWOT : WOT = transposeL WO)
    (hCC : CC = cent64 (matvecL WOT (matvecL WVT B1)))
    (hx1 : x1 = cent64 (matvecL WOT (matvecL WVT (hadL G1 (cent64 vai)))))
    (hE : SS = (6 + sx) + dE) (hC : SS = (6 + (sWo + (sWv + sb))) + dC) (hN : sN = 6 + (sWo + (sWv + (sg + (6 + sx)))))
    (hsig : chkSig sx Q (cent64 vai) lo hi = true)
    (hcore : chkRCore Q sN SS SA SBs SBn SBa RS RN RA AL lo hi (mkX0 dE dC CC vbj) x1 nl nh sl sh wb pS pN pA = true)
    (xa xb : Fin 64 → ℝ) (hxa : ∀ e, xa e = lR vai sx e) (hxb : ∀ e, xb e = lR vbj sx e)
    (g b : Fin 64 → ℚ) (hgq : ∀ e, (g e : ℝ) = lR G1 sg e) (hbq : ∀ e, (b e : ℝ) = lR B1 sb e)
    (Wv Wo : Fin 64 → Fin 64 → ℚ) (hWv : Wv = mQ WV sWv) (hWo : Wo = mQ WO sWo) :
    |(pN : ℝ) / 2 ^ SBn - X.nrm (cent (fun e => xb e + vm (vm (fun e => (g e : ℝ) * ln0 lnEps xa e + b e) Wv) Wo e))| ≤
        (RN : ℝ) / 2 ^ SBn ∧
    |(pS : ℝ) / 2 ^ SBs - sig lnEps (fun e => xb e + vm (vm (fun e => (g e : ℝ) * ln0 lnEps xa e + b e) Wv) Wo e)| ≤
        (RS : ℝ) / 2 ^ SBs ∧
    ∀ k (hk : k < AL.length) (hk' : k < pA.length), (AL[k]).length = 64 →
      |(pA[k] : ℝ) / 2 ^ SBa - ∑ e, ln0 lnEps (fun e => xb e + vm (vm (fun e => (g e : ℝ) * ln0 lnEps xa e + b e) Wv) Wo e) e *
        lR AL[k] SA e| ≤ (RA : ℝ) / 2 ^ SBa := by
  have hcl : (cent64 vai).length = 64 := by rw [cent64_length, hva]
  have hCl : CC.length = 64 := by rw [hCC, cent64_length, matvecL_length, hWOT, transposeL_length]
  have hx1l : x1.length = 64 := by rw [hx1, cent64_length, matvecL_length, hWOT, transposeL_length]
  -- σ1 bracket
  have hxe : xa = fun e : Fin 64 => (vai[e.val]'(by omega) : ℝ) / 2 ^ sx := funext fun e => by rw [hxa, lR_eq_get vai hva]
  obtain ⟨hlo, hσ1, hσ2⟩ := sig_bracket vai hva sx Q lo hi hsig
  rw [← hxe] at hσ1 hσ2
  have hP : (0 : ℝ) < 2 ^ Q := by positivity
  have hloR : (0 : ℝ) < (lo : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hlo) hP
  have hσ0 : 0 < sig lnEps xa := lt_of_lt_of_le hloR hσ1
  have hlh : lo ≤ hi := by
    have := (div_le_div_iff_of_pos_right hP).1 (le_trans hσ1 hσ2); exact_mod_cast this
  have ht1 : (2 : ℝ) ^ Q / hi ≤ 1 / sig lnEps xa := by
    have := one_div_le_one_div_of_le hσ0 hσ2; rwa [one_div_div] at this
  have ht2 : 1 / sig lnEps xa ≤ (2 : ℝ) ^ Q / lo := by
    have := one_div_le_one_div_of_le hloR hσ1; rwa [one_div_div] at this
  -- cent R1 = Y + t W
  have hR : ∀ e, cent (fun e => xb e + vm (vm (fun e => (g e : ℝ) * ln0 lnEps xa e + b e) Wv) Wo e) e =
      lR (mkX0 dE dC CC vbj) SS e + (1 / sig lnEps xa) * lR x1 sN e := by
    intro e
    rw [cent_add', cent_v1]
    have hW : lR x1 sN e = cent (vm (vm (fun e => (g e : ℝ) * cent xa e) Wv) Wo) e := by
      have hH : lR (hadL G1 (cent64 vai)) (sg + (6 + sx)) = fun e => (g e : ℝ) * cent xa e := by
        funext a
        rw [hadL_lR G1 _ hg hcl sg (6 + sx) a, ← hgq, cent64_lR vai hva sx a, show lR vai sx = xa from (funext hxa).symm]
      rw [hx1, hN, hWOT, hWVT, chain_lR _ WV WO (hadL_length G1 _ hg hcl) hWV hWO (sg + (6 + sx)) sWv sWo e, hWv, hWo, hH]
    have hY : lR (mkX0 dE dC CC vbj) SS e = cent xb e + cent (vm (vm (fun e => (b e : ℝ)) Wv) Wo) e := by
      rw [mkX0_lR dE dC CC vbj hCl hvb (6 + sx) (6 + (sWo + (sWv + sb))) SS hE hC e, cent64_lR vbj hvb sx e,
        show lR vbj sx = xb from (funext hxb).symm, hCC, hWOT, hWVT, chain_lR B1 WV WO hb hWV hWO sb sWv sWo e, hWv, hWo,
        show lR B1 sb = fun e => (b e : ℝ) from funext fun a => (hbq a).symm]
    rw [hW, hY]; ring
  exact rcore_sound Q sN SS SA SBs SBn SBa RS RN RA AL lo hi _ x1 nl nh sl sh wb pS pN pA hcore hlo hlh
    (mkX0_length dE dC CC vbj hCl hvb) hx1l _ ht1 ht2 _ hR

/-- Generic chunk assembly for `length == length && (zip).all f` checks. -/
theorem zipAll_chunk {α β : Type} (f : α × β → Bool) (xs : List α) (P : List β) (m C : ℕ) (hC : xs.length ≤ C * m)
    (h : ∀ c < C, (((xs.drop (c * m)).take m).length == ((P.drop (c * m)).take m).length &&
      (((xs.drop (c * m)).take m).zip ((P.drop (c * m)).take m)).all f) = true)
    (n : ℕ) (hn : n < xs.length) : ∃ hP : n < P.length, f (xs[n], P[n]) = true := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; rw [Nat.mul_zero] at hC; omega
    · exact h0
  have hc : n / m < C := by rw [Nat.div_lt_iff_lt_mul hm]; omega
  have ha1 : n / m * m ≤ n := Nat.div_mul_le_self n m
  have ha2 : n < n / m * m + m := by have := Nat.lt_div_mul_add (a := n) hm; omega
  have hk := h _ hc
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hk
  obtain ⟨hl, hall⟩ := hk
  generalize n / m * m = a at ha1 ha2 hl hall
  have ht : n - a < ((xs.drop a).take m).length := by simp [List.length_take, List.length_drop]; omega
  have hP' : n - a < ((P.drop a).take m).length := hl ▸ ht
  have hP : n < P.length := by simp [List.length_take, List.length_drop] at hP'; omega
  refine ⟨hP, ?_⟩
  have hz : n - a < (((xs.drop a).take m).zip ((P.drop a).take m)).length := by simp [List.length_zip]; omega
  have := hall _ (List.getElem_mem hz)
  rw [List.getElem_zip] at this
  simp only [List.getElem_take, List.getElem_drop] at this
  have e : a + (n - a) = n := by omega
  simp only [e] at this; exact this

end FiveAxioms.FC.Tab
