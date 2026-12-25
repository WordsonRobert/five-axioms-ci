import FiveAxioms.FC.VSem

/-! # FC6: certified V-table row, real form

`vrow_sound`: a passing sigma bracket and V-row check give
`|V(x, j)_k − cent(LN1(e0) Wv Wo) · F[:, k]| ≤ RADN / 2^(SB + aC + aN)`, for any layer-1 weights equal to the listed integers. -/

open Finset

namespace FiveAxioms.FC.Tab

open FiveAxioms.X

noncomputable def lR (l : List ℤ) (s : ℕ) : Fin 64 → ℝ := fun e => (l.getD e.val 0 : ℝ) / 2 ^ s
noncomputable def mQ (M : List (List ℤ)) (s : ℕ) : Fin 64 → Fin 64 → ℚ := fun a b => ((M.getD a []).getD b 0 : ℚ) / 2 ^ s

theorem cent_dot_swap (w F : Fin 64 → ℝ) : ∑ e, cent w e * F e = ∑ e, w e * cent F e := by
  simp only [cent, mean, sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum]; ring

theorem vm_dot (v F : Fin 64 → ℝ) (M : Fin 64 → Fin 64 → ℚ) :
    ∑ e, vm v M e * F e = ∑ a, v a * ∑ b, (M a b : ℝ) * F b := by
  simp only [vm, sum_mul, mul_sum]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem dotL_real (a b : List ℤ) (ha : a.length = 64) (hb : b.length = 64) (s t : ℕ) :
    ((dotL a b : ℤ) : ℝ) / 2 ^ (s + t) = ∑ i : Fin 64, lR a s i * lR b t i := by
  rw [dotL_fin a b ha hb]; push_cast; rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  simp only [lR, getD_eq a 0 i.val (by omega), getD_eq b 0 i.val (by omega), pow_add]; field_simp

theorem matvecL_length (M : List (List ℤ)) (c : List ℤ) : (matvecL M c).length = M.length := by simp [matvecL]

theorem matvec_lR (M : List (List ℤ)) (c : List ℤ) (hM : M.length = 64) (hr : ∀ a : Fin 64, (M.getD a.val []).length = 64)
    (hc : c.length = 64) (s t : ℕ) (a : Fin 64) :
    lR (matvecL M c) (s + t) a = ∑ b, (mQ M s a b : ℝ) * lR c t b := by
  have ha : a.val < M.length := by omega
  have e1 : (matvecL M c).getD a.val 0 = dotL (M.getD a.val []) c := by
    rw [getD_eq _ 0 a.val (by rw [matvecL_length]; omega), getD_eq M [] a.val ha]; simp [matvecL]
  simp only [lR]; rw [e1, dotL_real _ _ (hr a) hc s t]
  refine sum_congr rfl fun b _ => ?_
  simp only [mQ, lR]; push_cast; ring

theorem cent64_lR (c : List ℤ) (hc : c.length = 64) (SA : ℕ) (b : Fin 64) :
    lR (cent64 c) (6 + SA) b = cent (lR c SA) b := by
  simp only [lR, cent, mean]
  rw [getD_eq _ 0 b.val (by rw [cent64_length]; omega), cent64_get, lsum_fin c hc, getD_eq c 0 b.val (by omega)]
  push_cast
  have : ∀ i : Fin 64, c.getD i.val 0 = c[i.val]'(by omega) := fun i => getD_eq c 0 i.val (by omega)
  simp only [this]; rw [← sum_div, pow_add]; field_simp; ring

theorem hadL_length (g c : List ℤ) (hg : g.length = 64) (hc : c.length = 64) : (hadL g c).length = 64 := by
  simp [hadL, List.length_zipWith, hg, hc]

theorem hadL_lR (g c : List ℤ) (hg : g.length = 64) (hc : c.length = 64) (s t : ℕ) (a : Fin 64) :
    lR (hadL g c) (s + t) a = lR g s a * lR c t a := by
  simp only [lR]
  rw [getD_eq _ 0 a.val (by rw [hadL_length g c hg hc]; omega), getD_eq g 0 a.val (by omega), getD_eq c 0 a.val (by omega)]
  simp only [hadL, List.getElem_zipWith]; push_cast; rw [pow_add]; field_simp

theorem chkVRow_sound (KP KC KN RADN : ℤ) (Gs : List (List ℤ)) (gc b : List ℤ) (lo hi : ℤ) (p : List ℤ)
    (h : chkVRow KP KC KN RADN Gs gc b lo hi p = true) (k : ℕ) (hc : k < Gs.length) (hp : k < p.length) :
    |p[k] * KP * lo - dotL b Gs[k] * KC * lo - dotL gc Gs[k] * KN| ≤ RADN * lo ∧
    |p[k] * KP * hi - dotL b Gs[k] * KC * hi - dotL gc Gs[k] * KN| ≤ RADN * hi := by
  unfold chkVRow at h
  rw [List.all_eq_true] at h
  have hz : k < (Gs.zip p).length := by simp [List.length_zip]; omega
  have := h _ (List.getElem_mem hz)
  have e : (Gs.zip p)[k] = (Gs[k], p[k]) := List.getElem_zip
  rw [e] at this
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this

theorem chkVAtoms_sound (KP KC KN RADN : ℤ) (sx Q : ℕ) (Gs : List (List ℤ)) (g b : List ℤ) (vec : ℕ → ℕ → List ℤ) (WB : ℕ)
    (OFF : ℤ) (np : ℕ) (xs : List (ℕ × ℕ)) (S : List (ℤ × ℤ)) (P : List ℕ)
    (h : chkVAtoms KP KC KN RADN sx Q Gs g b vec WB OFF np xs S P = true) (t : ℕ) (ht : t < xs.length) :
    ∃ (hS : t < S.length) (hP : t < P.length), chkSig sx Q (cent64 (vec xs[t].1 xs[t].2)) S[t].1 S[t].2 = true ∧
      chkVRow KP KC KN RADN Gs (hadL g (cent64 (vec xs[t].1 xs[t].2))) b S[t].1 S[t].2 (unpk WB OFF np P[t]) = true := by
  unfold chkVAtoms at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hP : t < P.length := h1 ▸ ht
  have hS : t < S.length := h2 ▸ ht
  refine ⟨hS, hP, ?_⟩
  have hz : t < ((xs.zip S).zip P).length := by simp [List.length_zip]; omega
  have := h3 _ (List.getElem_mem hz)
  have e : ((xs.zip S).zip P)[t] = ((xs[t], S[t]), P[t]) := by
    rw [List.getElem_zip]; congr 1; exact List.getElem_zip
  rw [e] at this
  simpa only [Bool.and_eq_true] using this

theorem chkVAtoms_slice (KP KC KN RADN : ℤ) (sx Q : ℕ) (Gs : List (List ℤ)) (g b : List ℤ) (vec : ℕ → ℕ → List ℤ) (WB : ℕ)
    (OFF : ℤ) (np : ℕ) (xs : List (ℕ × ℕ)) (S : List (ℤ × ℤ)) (P : List ℕ) (a m : ℕ)
    (h : chkVAtoms KP KC KN RADN sx Q Gs g b vec WB OFF np ((xs.drop a).take m) ((S.drop a).take m) ((P.drop a).take m) = true)
    (n : ℕ) (hn1 : a ≤ n) (hn2 : n < a + m) (hx : n < xs.length) :
    ∃ (hS : n < S.length) (hP : n < P.length), chkSig sx Q (cent64 (vec xs[n].1 xs[n].2)) S[n].1 S[n].2 = true ∧
      chkVRow KP KC KN RADN Gs (hadL g (cent64 (vec xs[n].1 xs[n].2))) b S[n].1 S[n].2 (unpk WB OFF np P[n]) = true := by
  have ht : n - a < ((xs.drop a).take m).length := by simp [List.length_take, List.length_drop]; omega
  obtain ⟨hS', hP', r1, r2⟩ := chkVAtoms_sound KP KC KN RADN sx Q Gs g b vec WB OFF np _ _ _ h (n - a) ht
  have hS : n < S.length := by simp [List.length_take, List.length_drop] at hS'; omega
  have hP : n < P.length := by simp [List.length_take, List.length_drop] at hP'; omega
  refine ⟨hS, hP, ?_⟩
  simp only [List.getElem_take, List.getElem_drop] at r1 r2
  have e : a + (n - a) = n := by omega
  simp only [e] at r1 r2; exact ⟨r1, r2⟩

theorem chkVAtoms_all (KP KC KN RADN : ℤ) (sx Q : ℕ) (Gs : List (List ℤ)) (g b : List ℤ) (vec : ℕ → ℕ → List ℤ) (WB : ℕ)
    (OFF : ℤ) (np : ℕ) (xs : List (ℕ × ℕ)) (S : List (ℤ × ℤ)) (P : List ℕ) (m C : ℕ) (hC : xs.length ≤ C * m)
    (h : ∀ c < C, chkVAtoms KP KC KN RADN sx Q Gs g b vec WB OFF np ((xs.drop (c * m)).take m) ((S.drop (c * m)).take m)
      ((P.drop (c * m)).take m) = true)
    (n : ℕ) (hx : n < xs.length) :
    ∃ (hS : n < S.length) (hP : n < P.length), chkSig sx Q (cent64 (vec xs[n].1 xs[n].2)) S[n].1 S[n].2 = true ∧
      chkVRow KP KC KN RADN Gs (hadL g (cent64 (vec xs[n].1 xs[n].2))) b S[n].1 S[n].2 (unpk WB OFF np P[n]) = true := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; rw [Nat.mul_zero] at hC; omega
    · exact h0
  have hc : n / m < C := by rw [Nat.div_lt_iff_lt_mul hm]; omega
  exact chkVAtoms_slice KP KC KN RADN sx Q Gs g b vec WB OFF np xs S P _ m (h _ hc) n (Nat.div_mul_le_self n m)
    (by have := Nat.lt_div_mul_add (a := n) hm; omega) hx

theorem lR_eq_get (l : List ℤ) (hl : l.length = 64) (s : ℕ) (e : Fin 64) : lR l s e = (l[e.val]'(by omega) : ℝ) / 2 ^ s := by
  simp only [lR, getD_eq l 0 e.val (by omega)]

/-- **V row, real form.** -/
theorem vrow_sound (v gI bI : List ℤ) (WV WO cols Gs : List (List ℤ)) (sx sg sb sWv sWo SA SB Q : ℕ) (RADN lo hi : ℤ)
    (WB : ℕ) (OFF : ℤ) (np : ℕ) (P : List ℕ) (n k : ℕ)
    (hv : v.length = 64) (hg : gI.length = 64) (hb : bI.length = 64)
    (hWV : WV.length = 64) (hWVr : ∀ a : Fin 64, (WV.getD a.val []).length = 64)
    (hWO : WO.length = 64) (hWOr : ∀ a : Fin 64, (WO.getD a.val []).length = 64)
    (hk : k < Gs.length) (hck : (cols.getD k []).length = 64)
    (hGk : Gs.getD k [] = matvecL WV (matvecL WO (cent64 (cols.getD k []))))
    (hn : n < P.length) (hk2 : k < np)
    (hsig : chkSig sx Q (cent64 v) lo hi = true)
    (hrow : chkVRow (2 ^ ((sb + (sWv + (sWo + (6 + SA)))) + (sg + (6 + sx) + (sWv + (sWo + (6 + SA))))))
      (2 ^ (SB + (sg + (6 + sx) + (sWv + (sWo + (6 + SA))))))
      (2 ^ (Q + SB + (sb + (sWv + (sWo + (6 + SA)))))) RADN Gs (hadL gI (cent64 v)) bI lo hi (unpk WB OFF np P[n]) = true)
    (x : Fin 64 → ℝ) (hx : ∀ e, x e = lR v sx e) (g b : Fin 64 → ℚ) (hgq : ∀ e, (g e : ℝ) = lR gI sg e)
    (hbq : ∀ e, (b e : ℝ) = lR bI sb e) (Wv Wo : Fin 64 → Fin 64 → ℚ) (hWv : Wv = mQ WV sWv) (hWo : Wo = mQ WO sWo) :
    |tabR WB OFF np P SB n k - ∑ e, cent (vm (vm (fun e => (g e : ℝ) * ln0 lnEps x e + b e) Wv) Wo) e * colR cols SA k e| ≤
      (RADN : ℝ) / 2 ^ (SB + (sb + (sWv + (sWo + (6 + SA)))) + (sg + (6 + sx) + (sWv + (sWo + (6 + SA))))) := by
  set SG := sWv + (sWo + (6 + SA))
  set aC := sb + SG
  set aN := sg + (6 + sx) + SG
  set col := cols.getD k []
  set G := Gs.getD k []
  set c := cent64 v
  have hcl : c.length = 64 := by simp only [c, cent64_length, hv]
  have hG : G.length = 64 := by rw [hGk, matvecL_length, hWV]
  have hGk' : Gs[k] = G := (getD_eq Gs [] k hk).symm
  -- sigma bracket
  have hxe : x = fun e : Fin 64 => (v[e.val]'(by omega) : ℝ) / 2 ^ sx := funext fun e => by rw [hx, lR_eq_get v hv]
  obtain ⟨hlo, hσ1, hσ2⟩ := sig_bracket v hv sx Q lo hi hsig
  rw [← hxe] at hσ1 hσ2
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have hloR : (0 : ℝ) < (lo : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hlo) hQ
  have hhi : (0 : ℤ) < hi := by
    have : (0 : ℝ) < (hi : ℝ) / 2 ^ Q := lt_of_lt_of_le hloR (le_trans hσ1 hσ2)
    have := (div_pos_iff_of_pos_right hQ).1 this; exact_mod_cast this
  -- the two endpoint checks
  have hpk : k < (unpk WB OFF np P[n]).length := by rw [unpk_length]; exact hk2
  obtain ⟨r1, r2⟩ := chkVRow_sound _ _ _ RADN Gs _ bI lo hi _ hrow k hk hpk
  rw [hGk'] at r1 r2
  have e1 := endpoint_real _ (dotL bI G) (dotL (hadL gI c) G) RADN lo SB aC aN Q hlo r1
  have e2 := endpoint_real _ (dotL bI G) (dotL (hadL gI c) G) RADN hi SB aC aN Q hhi r2
  have hb' := between_endpoints _ _ _ _ _ _ (sig lnEps x) hloR hσ1 hσ2 e1 e2
  -- the exact value
  have hWO' : (matvecL WO (cent64 col)).length = 64 := by rw [matvecL_length, hWO]
  have hGa : ∀ a : Fin 64, lR G SG a = ∑ b', (Wv a b' : ℝ) * ∑ c', (Wo b' c' : ℝ) * cent (colR cols SA k) c' := by
    intro a
    rw [show G = matvecL WV (matvecL WO (cent64 col)) from hGk, matvec_lR WV _ hWV hWVr hWO' sWv _ a, hWv]
    refine sum_congr rfl fun b' _ => ?_
    rw [matvec_lR WO _ hWO hWOr (by rw [cent64_length, hck]) sWo _ b', hWo]
    refine congrArg (((mQ WV sWv a b' : ℚ) : ℝ) * ·) (sum_congr rfl fun c' _ => ?_)
    rw [cent64_lR col hck SA c']; rfl
  have hsum : ∑ e, cent (vm (vm (fun e => (g e : ℝ) * ln0 lnEps x e + b e) Wv) Wo) e * colR cols SA k e =
      ∑ a, ((g a : ℝ) * ln0 lnEps x a + b a) * lR G SG a := by
    rw [cent_dot_swap, vm_dot, vm_dot]; simp only [hGa]
  have hN : ((dotL (hadL gI c) G : ℤ) : ℝ) / 2 ^ aN = ∑ a, (g a : ℝ) * cent x a * lR G SG a := by
    rw [dotL_real _ _ (hadL_length gI c hg hcl) hG]
    refine sum_congr rfl fun a _ => ?_
    rw [hadL_lR gI c hg hcl, hgq, show x = lR v sx from funext hx, ← cent64_lR v hv sx a]
  have hC : ((dotL bI G : ℤ) : ℝ) / 2 ^ aC = ∑ a, (b a : ℝ) * lR G SG a := by
    rw [dotL_real _ _ hb hG]; exact sum_congr rfl fun a _ => by rw [← hbq a]
  have hval : ∑ a, ((g a : ℝ) * ln0 lnEps x a + b a) * lR G SG a =
      ((dotL bI G : ℤ) : ℝ) / 2 ^ aC + (((dotL (hadL gI c) G : ℤ) : ℝ) / 2 ^ aN) / sig lnEps x := by
    rw [hN, hC, sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    simp only [ln0]; ring
  have ht : tabR WB OFF np P SB n k = ((unpk WB OFF np P[n])[k] : ℝ) / 2 ^ SB := by
    simp only [tabR, getD_eq P 0 n hn, getD_eq _ 0 k hpk]
  rw [hsum, hval, ht, ← sub_sub]
  convert hb' using 2

end FiveAxioms.FC.Tab
