import FiveAxioms.L2BBox

/-! Core real-arithmetic lemmas of the L2-B soundness proof: weighted leak sums, LN2 denominator bounds (Cauchy–Schwarz lower bound,
triangle upper bound). -/

open Finset

namespace FiveAxioms.X.L2B

attribute [local irreducible] P

/-- Weighted sums with nonnegative weights of total mass at most `lk / 2^P`, of terms in `[dl, dh] / 2^P` with `dl ≤ 0 ≤ dh`. -/
theorem leak_sum_iv {ι : Type*} (V : Finset ι) (w a : ι → ℝ) (lk dl dh : ℤ) (hw : ∀ v ∈ V, 0 ≤ w v)
    (hW : ∑ v ∈ V, w v ≤ (lk : ℝ) / 2 ^ P) (hdl : dl ≤ 0) (hdh : 0 ≤ dh)
    (ha : ∀ v ∈ V, (dl : ℝ) / 2 ^ P ≤ a v ∧ a v ≤ (dh : ℝ) / 2 ^ P) :
    Iv.mem P (∑ v ∈ V, w v * a v) ⟨fdivP P (lk * dl), cdivP P (lk * dh)⟩ := by
  have hq := two_pow_P_pos
  have hdlr : (dl : ℝ) ≤ 0 := by exact_mod_cast hdl
  have hdhr : (0 : ℝ) ≤ dh := by exact_mod_cast hdh
  have hW0 : 0 ≤ ∑ v ∈ V, w v := Finset.sum_nonneg hw
  constructor
  · simp only
    calc ((fdivP P (lk * dl) : ℤ) : ℝ) / 2 ^ P ≤ ((lk * dl : ℤ) : ℝ) / 2 ^ P / 2 ^ P :=
          div_le_div_of_nonneg_right (ProvedX.fdivP_le P _) hq.le
      _ = ((lk : ℝ) / 2 ^ P) * ((dl : ℝ) / 2 ^ P) := by push_cast; ring
      _ ≤ (∑ v ∈ V, w v) * ((dl : ℝ) / 2 ^ P) := mul_le_mul_of_nonpos_right hW (div_nonpos_of_nonpos_of_nonneg hdlr hq.le)
      _ = ∑ v ∈ V, w v * ((dl : ℝ) / 2 ^ P) := Finset.sum_mul _ _ _
      _ ≤ ∑ v ∈ V, w v * a v := Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (ha v hv).1 (hw v hv)
  · simp only
    calc ∑ v ∈ V, w v * a v ≤ ∑ v ∈ V, w v * ((dh : ℝ) / 2 ^ P) :=
          Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (ha v hv).2 (hw v hv)
      _ = (∑ v ∈ V, w v) * ((dh : ℝ) / 2 ^ P) := (Finset.sum_mul _ _ _).symm
      _ ≤ ((lk : ℝ) / 2 ^ P) * ((dh : ℝ) / 2 ^ P) := mul_le_mul_of_nonneg_right hW (div_nonneg hdhr hq.le)
      _ = ((lk * dh : ℤ) : ℝ) / 2 ^ P / 2 ^ P := by push_cast; ring
      _ ≤ ((cdivP P (lk * dh) : ℤ) : ℝ) / 2 ^ P := div_le_div_of_nonneg_right (ProvedX.le_cdivP P _) hq.le

/-- Real dot product on `Fin 64`. -/
def dt (u v : Fin 64 → ℝ) : ℝ := ∑ e, u e * v e

theorem nrm_sq_dt (u : Fin 64 → ℝ) : X.nrm u ^ 2 = dt u u := by
  rw [ProvedX.nrm_sq, dt]; exact Finset.sum_congr rfl fun e _ => by ring

/-- Cauchy–Schwarz in the form used for the LN denominator: `⟨u, v⟩ ≤ ‖u‖ ‖v‖`. -/
theorem dt_le_nrm (u v : Fin 64 → ℝ) : dt u v ≤ X.nrm u * X.nrm v := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hn : X.nrm u * X.nrm v = Real.sqrt ((∑ e, u e ^ 2) * ∑ e, v e ^ 2) := by
    rw [X.nrm, X.nrm, ← Real.sqrt_mul (Finset.sum_nonneg fun e _ => sq_nonneg _)]
  rw [hn, dt]
  exact Real.le_sqrt_of_sq_le h

/-- `σ(y) = √(‖cent y‖²/64 + ε)`: bounds from bounds on `‖cent y‖²`. -/
theorem sig_lb_of (y : Fin 64 → ℝ) (lo : ℝ) (_hlo : 0 ≤ lo) (h : lo ^ 2 ≤ X.nrm (X.cent y) ^ 2 / 64 + lnEps) : lo ≤ X.sig lnEps y := by
  rw [X.sig, Nat.cast_ofNat]; exact Real.le_sqrt_of_sq_le h

theorem sig_ub_of (y : Fin 64 → ℝ) (hi : ℝ) (hhi : 0 ≤ hi) (h : X.nrm (X.cent y) ^ 2 / 64 + lnEps ≤ hi ^ 2) : X.sig lnEps y ≤ hi := by
  rw [X.sig, Nat.cast_ofNat]; exact Real.sqrt_le_iff.2 ⟨hhi, h⟩

theorem lnEps_eq : lnEps = 1 / 100000 := rfl

theorem sig_pos (y : Fin 64 → ℝ) : 0 < X.sig lnEps y := by
  rw [X.sig]; apply Real.sqrt_pos.2; rw [lnEps_eq]; positivity

theorem sig_ge_nrm (y : Fin 64 → ℝ) : X.nrm (X.cent y) / 8 ≤ X.sig lnEps y := by
  apply sig_lb_of _ _ (div_nonneg (ProvedX.nrm_nonneg _) (by norm_num))
  rw [lnEps_eq]; nlinarith [sq_nonneg (X.nrm (X.cent y))]

/-- Bounds on `σ(κ)` from the `slo`/`shi` integer checks. -/
theorem sig_bounds (y : Fin 64 → ℝ) (n2 : Iv) (hn2 : Iv.mem P (X.nrm (X.cent y) ^ 2) n2) (slo shi : ℤ) (hslo : 0 < slo)
    (h1 : 6400000 * slo ^ 2 ≤ 100000 * n2.lo * 2 ^ P + 64 * 2 ^ (2 * P))
    (h2 : 100000 * n2.hi * 2 ^ P + 64 * 2 ^ (2 * P) ≤ 6400000 * shi ^ 2) (hshi : 0 ≤ shi) :
    Iv.mem P (X.sig lnEps y) ⟨slo, shi⟩ := by
  have hq := two_pow_P_pos
  obtain ⟨a1, a2⟩ := hn2
  have h1r : (6400000 : ℝ) * slo ^ 2 ≤ 100000 * n2.lo * 2 ^ P + 64 * 2 ^ (2 * P) := by exact_mod_cast h1
  have h2r : (100000 : ℝ) * n2.hi * 2 ^ P + 64 * 2 ^ (2 * P) ≤ 6400000 * shi ^ 2 := by exact_mod_cast h2
  have hP2 : (2 : ℝ) ^ (2 * P) = 2 ^ P * 2 ^ P := by rw [two_mul, pow_add]
  rw [hP2] at h1r h2r
  constructor
  · simp only
    apply sig_lb_of _ _ (div_nonneg (by exact_mod_cast hslo.le) hq.le)
    rw [lnEps_eq, div_pow]
    rw [div_le_iff₀ hq] at a1
    rw [div_le_iff₀ (by positivity)]
    have : (n2.lo : ℝ) ≤ X.nrm (X.cent y) ^ 2 * 2 ^ P := a1
    nlinarith
  · simp only
    apply sig_ub_of _ _ (div_nonneg (by exact_mod_cast hshi) hq.le)
    rw [lnEps_eq, div_pow]
    rw [le_div_iff₀ hq] at a2
    rw [le_div_iff₀ (by positivity)]
    nlinarith

theorem nrm_fsum_le {ι : Type*} (V : Finset ι) (g : ι → Fin 64 → ℝ) :
    X.nrm (fun e => ∑ v ∈ V, g v e) ≤ ∑ v ∈ V, X.nrm (g v) := by
  classical
  induction V using Finset.induction_on with
  | empty => simp [X.nrm]
  | insert a V ha ih =>
    have e1 : (fun e => ∑ v ∈ insert a V, g v e) = fun e => g a e + ∑ v ∈ V, g v e := by
      funext e; rw [Finset.sum_insert ha]
    rw [e1, Finset.sum_insert ha]
    have := ProvedX.nrm_add_le (g a) (fun e => ∑ v ∈ V, g v e)
    linarith

theorem nrm_le_of_sq (u : Fin 64 → ℝ) (m : ℤ) (bnd : ℤ) (hb : 0 ≤ bnd) (h1 : X.nrm u ^ 2 ≤ (m : ℝ) / 2 ^ P)
    (h2 : m * 2 ^ P ≤ bnd ^ 2) : X.nrm u ≤ (bnd : ℝ) / 2 ^ P := by
  have hq := two_pow_P_pos
  have hbr : (0 : ℝ) ≤ bnd := by exact_mod_cast hb
  have h2r : (m : ℝ) * 2 ^ P ≤ (bnd : ℝ) ^ 2 := by exact_mod_cast h2
  have : X.nrm u ^ 2 ≤ ((bnd : ℝ) / 2 ^ P) ^ 2 := by
    rw [div_pow]; refine h1.trans ?_; rw [div_le_div_iff₀ hq (by positivity)]; nlinarith
  exact (pow_le_pow_iff_left₀ (ProvedX.nrm_nonneg u) (div_nonneg hbr hq.le) two_ne_zero).1 this

/-- LN2 denominator of the perturbed residual `x`, `cent x = cent κ + ∑ w_v D_v`: lower bound by Cauchy–Schwarz against `cent κ`
(numerator `⟨cent x, cent κ⟩ ≥ Lnum / 2^P > 0`), upper bound by the triangle inequality. -/
theorem sigx_bounds {ι : Type*} (V : Finset ι) (w : ι → ℝ) (Dv : ι → Fin 64 → ℝ) (κ x : Fin 64 → ℝ)
    (hx : X.cent x = fun e => X.cent κ e + ∑ v ∈ V, w v * Dv v e) (hw : ∀ v ∈ V, 0 ≤ w v) (lk : ℤ) (hlk : 0 ≤ lk)
    (hW : ∑ v ∈ V, w v ≤ (lk : ℝ) / 2 ^ P) (n2 : Iv) (hn2 : Iv.mem P (X.nrm (X.cent κ) ^ 2) n2)
    (dneg : ℤ) (hdneg : 0 ≤ dneg) (hD1 : ∀ v ∈ V, -(dneg : ℝ) / 2 ^ P ≤ dt (Dv v) (X.cent κ))
    (md2 maxd : ℤ) (hD2 : ∀ v ∈ V, X.nrm (Dv v) ^ 2 ≤ (md2 : ℝ) / 2 ^ P) (hmaxd : 0 ≤ maxd) (hm : md2 * 2 ^ P ≤ maxd ^ 2)
    (pkn : ℤ) (hpkn : 0 ≤ pkn) (hp : max n2.hi 0 * 2 ^ P ≤ pkn ^ 2)
    (shi : ℤ) (hshi : X.sig lnEps κ ≤ (shi : ℝ) / 2 ^ P)
    (Sup : ℤ) (hS : 100000 * (pkn + cdivP P (lk * maxd)) ^ 2 + 64 * 2 ^ (2 * P) ≤ 6400000 * Sup ^ 2) (hSup : 0 < Sup)
    (hLlo : 0 < (if 0 < n2.lo - cdivP P (lk * dneg) then (n2.lo - cdivP P (lk * dneg)) * 2 ^ P / (64 * shi) else 0)) :
    Iv.mem P (X.sig lnEps x)
      ⟨if 0 < n2.lo - cdivP P (lk * dneg) then (n2.lo - cdivP P (lk * dneg)) * 2 ^ P / (64 * shi) else 0, Sup⟩ := by
  have hq := two_pow_P_pos
  set Pk := X.cent κ
  set Px := X.cent x
  have hlkr : (0 : ℝ) ≤ lk := by exact_mod_cast hlk
  -- upper bound
  have hPk : X.nrm Pk ≤ (pkn : ℝ) / 2 ^ P := by
    refine nrm_le_of_sq Pk (max n2.hi 0) pkn hpkn ?_ hp
    refine hn2.2.trans (div_le_div_of_nonneg_right ?_ hq.le); exact_mod_cast le_max_left _ _
  have hDn : ∀ v ∈ V, X.nrm (Dv v) ≤ (maxd : ℝ) / 2 ^ P := fun v hv => nrm_le_of_sq _ md2 maxd hmaxd (hD2 v hv) hm
  have hPx : X.nrm Px ≤ ((pkn + cdivP P (lk * maxd) : ℤ) : ℝ) / 2 ^ P := by
    rw [hx]
    have t1 := ProvedX.nrm_add_le Pk (fun e => ∑ v ∈ V, w v * Dv v e)
    have t2 := nrm_fsum_le V (fun v e => w v * Dv v e)
    have hsum : ∑ v ∈ V, X.nrm (fun e => w v * Dv v e) ≤ ((lk : ℝ) / 2 ^ P) * ((maxd : ℝ) / 2 ^ P) := by
      calc ∑ v ∈ V, X.nrm (fun e => w v * Dv v e) = ∑ v ∈ V, w v * X.nrm (Dv v) := by
            refine Finset.sum_congr rfl fun v hv => ?_; rw [ProvedX.nrm_smul, abs_of_nonneg (hw v hv)]
        _ ≤ ∑ v ∈ V, w v * ((maxd : ℝ) / 2 ^ P) := Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hDn v hv) (hw v hv)
        _ = (∑ v ∈ V, w v) * ((maxd : ℝ) / 2 ^ P) := (Finset.sum_mul _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hW (div_nonneg (by exact_mod_cast hmaxd) hq.le)
    have hc := ProvedX.le_cdivP P (lk * maxd)
    have e1 : ((lk : ℝ) / 2 ^ P) * ((maxd : ℝ) / 2 ^ P) = ((lk * maxd : ℤ) : ℝ) / 2 ^ P / 2 ^ P := by push_cast; ring
    have e2 : (((cdivP P (lk * maxd) : ℤ) : ℝ)) / 2 ^ P ≥ ((lk * maxd : ℤ) : ℝ) / 2 ^ P / 2 ^ P :=
      div_le_div_of_nonneg_right hc hq.le
    push_cast at e1 e2 ⊢
    rw [add_div]; linarith [t1, t2]
  set rad : ℤ := pkn + cdivP P (lk * maxd)
  have hrad : (0 : ℝ) ≤ rad := by
    have := (ProvedX.nrm_nonneg _).trans hPx
    exact (div_nonneg_iff.1 this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.2 hq))
  constructor
  swap
  · simp only
    apply sig_ub_of _ _ (div_nonneg (by exact_mod_cast hSup.le) hq.le)
    have hSr : (100000 : ℝ) * rad ^ 2 + 64 * (2 ^ P * 2 ^ P) ≤ 6400000 * Sup ^ 2 := by
      have := hS; rw [two_mul, pow_add] at this; exact_mod_cast this
    have hsq : X.nrm Px ^ 2 ≤ ((rad : ℝ) / 2 ^ P) ^ 2 := pow_le_pow_left₀ (ProvedX.nrm_nonneg _) hPx 2
    rw [lnEps_eq, div_pow]
    rw [div_pow] at hsq
    have : X.nrm Px ^ 2 * (2 ^ P) ^ 2 ≤ (rad : ℝ) ^ 2 := by rwa [le_div_iff₀ (by positivity)] at hsq
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  · simp only
    set Lnum := n2.lo - cdivP P (lk * dneg)
    by_cases hLn : 0 < Lnum
    swap
    · rw [if_neg hLn] at hLlo; exact absurd hLlo (lt_irrefl 0)
    rw [if_pos hLn] at hLlo ⊢
    have hLnr : (0 : ℝ) < Lnum := by exact_mod_cast hLn
    have hsk := sig_pos κ
    have hshir : (0 : ℝ) < shi := by
      have : (0 : ℝ) < shi / 2 ^ P := hsk.trans_le hshi
      exact (div_pos_iff.1 this).elim (fun h => h.1) (fun h => absurd h.2 (not_lt.2 hq.le))
    -- numerator
    have hnum : (Lnum : ℝ) / 2 ^ P ≤ dt Px Pk := by
      have e1 : dt Px Pk = X.nrm Pk ^ 2 + ∑ v ∈ V, w v * dt (Dv v) Pk := by
        rw [nrm_sq_dt, hx]
        simp only [dt, add_mul, Finset.sum_add_distrib]
        rw [add_right_inj]
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun e _ => by ring
      have e2 : -(((lk : ℝ) / 2 ^ P) * ((dneg : ℝ) / 2 ^ P)) ≤ ∑ v ∈ V, w v * dt (Dv v) Pk := by
        calc -(((lk : ℝ) / 2 ^ P) * ((dneg : ℝ) / 2 ^ P)) ≤ -((∑ v ∈ V, w v) * ((dneg : ℝ) / 2 ^ P)) :=
              neg_le_neg (mul_le_mul_of_nonneg_right hW (div_nonneg (by exact_mod_cast hdneg) hq.le))
          _ = ∑ v ∈ V, w v * (-(dneg : ℝ) / 2 ^ P) := by rw [Finset.sum_mul, ← Finset.sum_neg_distrib]; congr 1; ext v; ring
          _ ≤ _ := Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hD1 v hv) (hw v hv)
      have hc := ProvedX.le_cdivP P (lk * dneg)
      have e3 : ((lk * dneg : ℤ) : ℝ) / 2 ^ P / 2 ^ P ≤ ((cdivP P (lk * dneg) : ℤ) : ℝ) / 2 ^ P := div_le_div_of_nonneg_right hc hq.le
      have e4 : ((lk : ℝ) / 2 ^ P) * ((dneg : ℝ) / 2 ^ P) = ((lk * dneg : ℤ) : ℝ) / 2 ^ P / 2 ^ P := by push_cast; ring
      have e5 := hn2.1
      have e6 : (Lnum : ℝ) / 2 ^ P = (n2.lo : ℝ) / 2 ^ P - ((cdivP P (lk * dneg) : ℤ) : ℝ) / 2 ^ P := by
        simp only [Lnum]; push_cast; ring
      rw [e1, e6]; linarith
    -- Cauchy–Schwarz: dt Px Pk ≤ ‖Px‖ ‖Pk‖ ≤ ‖Px‖ · 8 shi / 2^P
    have hcs := dt_le_nrm Px Pk
    have hPk8 : X.nrm Pk ≤ 8 * ((shi : ℝ) / 2 ^ P) := by have := sig_ge_nrm κ; linarith
    have hPx0 := ProvedX.nrm_nonneg Px
    have hPxlb : (Lnum : ℝ) / (8 * shi) ≤ X.nrm Px := by
      have : (Lnum : ℝ) / 2 ^ P ≤ X.nrm Px * (8 * ((shi : ℝ) / 2 ^ P)) :=
        hnum.trans (hcs.trans (mul_le_mul_of_nonneg_left hPk8 hPx0))
      rw [div_le_iff₀ (by positivity)]
      have e : X.nrm Px * (8 * ((shi : ℝ) / 2 ^ P)) = X.nrm Px * (8 * shi) / 2 ^ P := by ring
      rw [e, div_le_div_iff_of_pos_right hq] at this; exact this
    have hsx := sig_ge_nrm x
    have hshiz : 0 < shi := by exact_mod_cast hshir
    have h64 : (0 : ℝ) < ((64 * shi : ℤ) : ℝ) := by push_cast; linarith
    have hfl : (((Lnum * 2 ^ P / (64 * shi)) : ℤ) : ℝ) ≤ ((Lnum * 2 ^ P : ℤ) : ℝ) / ((64 * shi : ℤ) : ℝ) := by
      rw [le_div_iff₀ h64]; exact_mod_cast Int.ediv_mul_le _ (by omega)
    calc ((Lnum * 2 ^ P / (64 * shi) : ℤ) : ℝ) / 2 ^ P ≤ ((Lnum * 2 ^ P : ℤ) : ℝ) / ((64 * shi : ℤ) : ℝ) / 2 ^ P :=
          div_le_div_of_nonneg_right hfl hq.le
      _ = (Lnum : ℝ) / (8 * shi) / 8 := by push_cast; field_simp; ring
      _ ≤ X.nrm Px / 8 := div_le_div_of_nonneg_right hPxlb (by norm_num)
      _ ≤ X.sig lnEps x := hsx

end FiveAxioms.X.L2B
