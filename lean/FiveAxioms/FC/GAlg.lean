import FiveAxioms.FC.GSem
import FiveAxioms.FC.MatL
import FiveAxioms.FC.VRow

/-! # FC6: the Gram certificates in θ form

`A0m θ = (1/8) P g2 Wq2 Wk2ᵀ g2 P`, `MVm θ = g2 Wv2 Wo2 P`, `M1m θ = g1 Wv1 Wo1 P` (P the centring projection). The tail
matrices are these minus the stored rank-16 parts; `certA`, `certV`, `cert1` turn kernel-checked row identities and Gram rows
into `‖X v‖ ≤ c ‖v‖`, and `certQ` does the same for a stored 64 × 16 factor. -/

open Finset Matrix

namespace FiveAxioms.FC.Tab

open FiveAxioms.X

noncomputable def Pm : Matrix (Fin 64) (Fin 64) ℝ := fun i j => (if i = j then 1 else 0) - 1 / 64
noncomputable def qM (M : Fin 64 → Fin 64 → ℚ) : Matrix (Fin 64) (Fin 64) ℝ := fun a b => (M a b : ℝ)
noncomputable def qD (g : Fin 64 → ℚ) : Matrix (Fin 64) (Fin 64) ℝ := Matrix.diagonal fun e => (g e : ℝ)

noncomputable def A0m (θ : L2W 8 63 64) : Matrix (Fin 64) (Fin 64) ℝ :=
  (1 / 8 : ℝ) • (Pm * qD θ.g2 * qM θ.Wq2 * (qM θ.Wk2)ᵀ * qD θ.g2 * Pm)
noncomputable def MVm (θ : L3W 8 63 64) : Matrix (Fin 64) (Fin 64) ℝ := qD θ.g2 * qM θ.Wv2 * qM θ.Wo2 * Pm
noncomputable def M1m (θ : L2W 8 63 64) : Matrix (Fin 64) (Fin 64) ℝ := qD θ.toL1W.g * qM θ.Wv * qM θ.Wo * Pm

theorem P64_shp : shp 64 64 P64 := ⟨by simp [P64], fun i => by rw [P64, gD_range _ _ _ _ i.isLt]; simp⟩

theorem toM_P64 : toM 64 64 P64 6 = Pm := by
  ext i j; simp only [toM, Pm, P64]; rw [gD_range _ _ _ _ i.isLt, gD_range _ _ _ _ j.isLt]
  by_cases h : i.val = j.val
  · rw [if_pos h, if_pos (Fin.ext h)]; norm_num
  · rw [if_neg h, if_neg (fun e => h (congrArg Fin.val e))]; norm_num

theorem Pm_tr : Pmᵀ = Pm := by
  ext i j; simp only [Pm, Matrix.transpose_apply]; by_cases h : i = j
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem toM_shift {m n : ℕ} (L : List (List ℤ)) (s t : ℕ) : toM m n L (s + t) = (1 / 2 ^ t : ℝ) • toM m n L s := by
  ext i j; simp only [toM, Matrix.smul_apply, smul_eq_mul]; rw [pow_add]; field_simp

theorem qM_mQ (M : List (List ℤ)) (s : ℕ) : qM (mQ M s) = toM 64 64 M s := by
  ext a b; simp only [qM, mQ, toM]; push_cast; rfl

theorem qD_toV (g : Fin 64 → ℚ) (G : List ℤ) (s : ℕ) (h : ∀ e, g e = (G.getD e.val 0 : ℚ) / 2 ^ s) :
    qD g = Matrix.diagonal (toV 64 G s) := by
  ext a b; simp only [qD, Matrix.diagonal_apply, toV]; split_ifs
  · rw [h]; push_cast; rfl
  · rfl

theorem list_ext_rows (B F : List (List ℤ)) (n : ℕ) (hB : B.length = n) (hF : F.length = n)
    (h : ∀ i < n, B.getD i [] = F.getD i []) : B = F := by
  apply List.ext_getElem (by rw [hB, hF]); intro i h1 h2
  have := h i (by rw [← hB]; exact h1)
  rwa [getD_eq _ [] i h1, getD_eq _ [] i h2] at this

/-- The Gram certificate in matrix form: `XT` the columns of `X`. -/
theorem gram_mat {m n : ℕ} (XT L : List (List ℤ)) (Xm : Matrix (Fin m) (Fin n) ℝ) (cI : ℤ) (sx sc SL S2 e1 e2 e3 : ℕ)
    (hX : ∀ k j, Xm k j = (((XT.getD j.val []).getD k.val 0 : ℤ) : ℝ) / 2 ^ sx)
    (hXT : ∀ i : Fin n, (XT.getD i.val []).length = m) (hL : ∀ i : Fin n, (L.getD i.val []).length = n)
    (h1 : S2 = e1 + 2 * sc) (h2 : S2 = e2 + 2 * sx) (h3 : S2 = e3 + 2 * SL) (hc : 0 ≤ cI)
    (h : ∀ i : Fin n, chkGramRow XT L cI e1 e2 e3 n i.val = true) (v : Fin n → ℝ) :
    X.nrm (fun k => ∑ j, Xm k j * v j) ≤ ((cI : ℝ) / 2 ^ sc) * X.nrm v := by
  have := gram_sound XT L cI sx sc SL S2 e1 e2 e3 hXT hL h1 h2 h3 hc h v
  simpa only [hX] using this

/-- The X list of a tail certificate is a matrix of the given shape. -/
theorem trL_entry (XAr : List (List ℤ)) (h : shp 64 64 XAr) (sx : ℕ) (k j : Fin 64) :
    toM 64 64 XAr sx k j = ((((trL 64 XAr).getD j.val []).getD k.val 0 : ℤ) : ℝ) / 2 ^ sx := by
  simp only [toM, trL_get h]

/-- **Gram certificate A** (score-gap tail `A0 − al sA beᵀ`). -/
theorem certA (θ : L2W 8 63 64) (WQ WK Y1A ZA XAr L AL BE : List (List ℤ)) (G2 SA : List ℤ) (cI : ℤ)
    (sq sk sg sal sbe ssa sx sc SL S2 e1 e2 e3 ea eb : ℕ)
    (hq : θ.Wq2 = mQ WQ sq) (hk : θ.Wk2 = mQ WK sk) (hg : ∀ e, θ.g2 e = (G2.getD e.val 0 : ℚ) / 2 ^ sg)
    (sWQ : shp 64 64 WQ) (sWK : shp 64 64 WK) (lG2 : G2.length = 64) (sAL : shp 16 64 AL) (sBE : shp 16 64 BE)
    (lSA : SA.length = 16)
    (hY : Y1A = mmT WQ WK) (hZ : ZA = mmT P64 (colSc (rowSc G2 Y1A) G2))
    (hX : XAr = subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) ea eb)
    (hea : sx = 6 + (6 + (sg + (sq + sk) + sg)) + 3 + ea) (heb : sx = sal + ssa + sbe + eb)
    (sL : ∀ i : Fin 64, (L.getD i.val []).length = 64)
    (h1 : S2 = e1 + 2 * sc) (h2 : S2 = e2 + 2 * sx) (h3 : S2 = e3 + 2 * SL) (hc : 0 ≤ cI)
    (hrows : ∀ i : Fin 64, chkGramRow (trL 64 XAr) L cI e1 e2 e3 64 i.val = true) (v : Fin 64 → ℝ) :
    X.nrm (fun k => ∑ j, (A0m θ - toM 64 16 (trL 64 AL) sal * Matrix.diagonal (toV 16 SA ssa) *
      (toM 64 16 (trL 64 BE) sbe)ᵀ) k j * v j) ≤ ((cI : ℝ) / 2 ^ sc) * X.nrm v := by
  have sY : shp 64 64 Y1A := hY ▸ mmT_shp sWQ sWK
  have sM2 : shp 64 64 (colSc (rowSc G2 Y1A) G2) := colSc_shp lG2 (rowSc_shp lG2 sY)
  have sZ : shp 64 64 ZA := hZ ▸ mmT_shp P64_shp sM2
  have sA0 : shp 64 64 (mmT P64 ZA) := mmT_shp P64_shp sZ
  have sALt : shp 64 16 (colSc (trL 64 AL) SA) := colSc_shp lSA (trL_shp sAL)
  have sR : shp 64 64 (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) := mmT_shp sALt (trL_shp sBE)
  have sX : shp 64 64 XAr := hX ▸ subSh_shp sA0 sR ea eb
  have hG : qD θ.g2 = Matrix.diagonal (toV 64 G2 sg) := qD_toV _ _ _ hg
  -- the matrix identity
  have hM : toM 64 64 XAr sx = A0m θ - toM 64 16 (trL 64 AL) sal * Matrix.diagonal (toV 16 SA ssa) *
      (toM 64 16 (trL 64 BE) sbe)ᵀ := by
    have e1 := toM_subSh sA0 sR sx (6 + (6 + (sg + (sq + sk) + sg)) + 3) (sal + ssa + sbe) ea eb hea heb
    rw [← hX] at e1
    rw [e1]
    have eA : toM 64 64 (mmT P64 ZA) (6 + (6 + (sg + (sq + sk) + sg)) + 3) = A0m θ := by
      rw [toM_shift, toM_mmT P64_shp sZ, toM_P64]
      have eZ : toM 64 64 ZA (6 + (sg + (sq + sk) + sg)) = Pm * (qD θ.g2 * qM θ.Wq2 * (qM θ.Wk2)ᵀ * qD θ.g2)ᵀ := by
        rw [hZ, toM_mmT P64_shp sM2, toM_P64, toM_colSc lG2 (rowSc_shp lG2 sY), toM_rowSc lG2 sY, hY, toM_mmT sWQ sWK,
          hq, hk, qM_mQ, qM_mQ, hG]
        simp only [Matrix.mul_assoc]
      rw [eZ, Matrix.transpose_mul, Matrix.transpose_transpose, Pm_tr, A0m]
      rw [show (1 / 2 ^ 3 : ℝ) = 1 / 8 by norm_num]; simp only [Matrix.mul_assoc]
    have eR : toM 64 64 (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) (sal + ssa + sbe) =
        toM 64 16 (trL 64 AL) sal * Matrix.diagonal (toV 16 SA ssa) * (toM 64 16 (trL 64 BE) sbe)ᵀ := by
      rw [toM_mmT sALt (trL_shp sBE), toM_colSc lSA (trL_shp sAL)]
    rw [eA, eR]
  refine gram_mat (trL 64 XAr) L _ cI sx sc SL S2 e1 e2 e3 (fun k j => ?_) (trL_shp sX).2 sL h1 h2 h3 hc hrows v
  rw [← trL_entry XAr sX sx k j, hM]

/-- **Gram certificate V/1 shape**: `diag(g) Wa Wb P − Ul Urᵀ`, with `Y = Wa Wb`. -/
theorem certMV (Wa Wb Y XAr L Ul Ur : List (List ℤ)) (G : List ℤ) (cI : ℤ) (ga gb : Fin 64 → Fin 64 → ℚ) (gg : Fin 64 → ℚ)
    (sa sb sg sul sur sx sc SL S2 e1 e2 e3 ea eb : ℕ)
    (ha : ga = mQ Wa sa) (hb : gb = mQ Wb sb) (hg : ∀ e, gg e = (G.getD e.val 0 : ℚ) / 2 ^ sg)
    (sWa : shp 64 64 Wa) (sWb : shp 64 64 Wb) (lG : G.length = 64) (sUl : shp 64 16 Ul) (sUr : shp 64 16 Ur)
    (hY : Y = mmT Wa (trL 64 Wb)) (hX : XAr = subSh (mmT (rowSc G Y) P64) (mmT Ul Ur) ea eb)
    (hea : sx = sg + (sa + sb) + 6 + ea) (heb : sx = sul + sur + eb)
    (sL : ∀ i : Fin 64, (L.getD i.val []).length = 64)
    (h1 : S2 = e1 + 2 * sc) (h2 : S2 = e2 + 2 * sx) (h3 : S2 = e3 + 2 * SL) (hc : 0 ≤ cI)
    (hrows : ∀ i : Fin 64, chkGramRow (trL 64 XAr) L cI e1 e2 e3 64 i.val = true) (v : Fin 64 → ℝ) :
    X.nrm (fun k => ∑ j, (qD gg * qM ga * qM gb * Pm - toM 64 16 Ul sul * (toM 64 16 Ur sur)ᵀ) k j * v j) ≤
      ((cI : ℝ) / 2 ^ sc) * X.nrm v := by
  have sY : shp 64 64 Y := hY ▸ mmT_shp sWa (trL_shp sWb)
  have sGY : shp 64 64 (rowSc G Y) := rowSc_shp lG sY
  have sM : shp 64 64 (mmT (rowSc G Y) P64) := mmT_shp sGY P64_shp
  have sR : shp 64 64 (mmT Ul Ur) := mmT_shp sUl sUr
  have sX : shp 64 64 XAr := hX ▸ subSh_shp sM sR ea eb
  have hM : toM 64 64 XAr sx = qD gg * qM ga * qM gb * Pm - toM 64 16 Ul sul * (toM 64 16 Ur sur)ᵀ := by
    have e1 := toM_subSh sM sR sx (sg + (sa + sb) + 6) (sul + sur) ea eb hea heb
    rw [← hX] at e1
    rw [e1, toM_mmT sUl sUr, toM_mmT sGY P64_shp, toM_P64, Pm_tr, toM_rowSc lG sY, hY, toM_mmT sWa (trL_shp sWb),
      toM_trL sWb, Matrix.transpose_transpose, ha, hb, qM_mQ, qM_mQ, qD_toV _ _ _ hg]
    simp only [Matrix.mul_assoc]
  refine gram_mat (trL 64 XAr) L _ cI sx sc SL S2 e1 e2 e3 (fun k j => ?_) (trL_shp sX).2 sL h1 h2 h3 hc hrows v
  rw [← trL_entry XAr sX sx k j, hM]

/-- **Gram certificate for a stored 64 × 16 factor** (`‖Q v‖ ≤ c ‖v‖ ≤ √o ‖v‖` when `c² ≤ o`). -/
theorem certQ (Q L : List (List ℤ)) (cI : ℤ) (sq sc SL S2 e1 e2 e3 : ℕ) (o : ℝ)
    (sQ : shp 16 64 Q) (sL : ∀ i : Fin 16, (L.getD i.val []).length = 16)
    (h1 : S2 = e1 + 2 * sc) (h2 : S2 = e2 + 2 * sq) (h3 : S2 = e3 + 2 * SL) (hc : 0 ≤ cI) (ho : ((cI : ℝ) / 2 ^ sc) ^ 2 ≤ o)
    (hrows : ∀ i : Fin 16, chkGramRow Q L cI e1 e2 e3 16 i.val = true) (v : Fin 16 → ℝ) :
    X.nrm (fun k => ∑ j, (toM 16 64 Q sq)ᵀ k j * v j) ≤ Real.sqrt o * X.nrm v := by
  have h := gram_mat Q L (toM 16 64 Q sq)ᵀ cI sq sc SL S2 e1 e2 e3 (fun k j => rfl) sQ.2 sL h1 h2 h3 hc hrows v
  have hc0 : (0 : ℝ) ≤ (cI : ℝ) / 2 ^ sc := by positivity
  have : (cI : ℝ) / 2 ^ sc ≤ Real.sqrt o := Real.le_sqrt_of_sq_le ho
  exact h.trans (mul_le_mul_of_nonneg_right this (nrm_nonneg' v))

end FiveAxioms.FC.Tab
