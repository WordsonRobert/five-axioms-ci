import FiveAxioms.L2BCore

/-! Bilinear decomposition of the layer-2 score gap: `s_net − S_M = STR + K + Q + X`. -/

open Finset

namespace FiveAxioms.X.L2B
open L2Data

attribute [local irreducible] P bdot kdot SL OFF

abbrev Vec := Fin 64 → ℝ

/-- Real matrix–vector product (row vector times matrix). -/
def mv (u : Vec) (M : Fin 64 → Fin 64 → ℝ) : Vec := fun f => ∑ e, u e * M e f
/-- Hadamard product. -/
def hd (g u : Vec) : Vec := fun e => g e * u e
/-- The layer-2 bilinear form on LN2-normalised directions. -/
def Bf (g : Vec) (Mq Mk : Fin 64 → Fin 64 → ℝ) (u u' : Vec) : ℝ := dt (mv (hd g u) Mq) (mv (hd g u') Mk)
/-- `wK(Q) = g ⊙ (Mk Q)`: `⟨Q, mv (g ⊙ z) Mk⟩ = ⟨wK, z⟩`. -/
def wvec (g : Vec) (M : Fin 64 → Fin 64 → ℝ) (Q : Vec) : Vec := fun e => g e * ∑ f, M e f * Q f

theorem dt_mv_hd (g Q z : Vec) (M : Fin 64 → Fin 64 → ℝ) : dt Q (mv (hd g z) M) = dt (wvec g M Q) z := by
  simp only [dt, mv, hd, wvec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring

theorem dt_comm (u v : Vec) : dt u v = dt v u := by simp only [dt]; exact Finset.sum_congr rfl fun e _ => by ring

theorem dt_add_left (u u' v : Vec) : dt (fun e => u e + u' e) v = dt u v + dt u' v := by
  simp only [dt, add_mul, Finset.sum_add_distrib]
theorem dt_sub_left (u u' v : Vec) : dt (fun e => u e - u' e) v = dt u v - dt u' v := by
  simp only [dt, sub_mul, Finset.sum_sub_distrib]
theorem dt_add_right (u v v' : Vec) : dt u (fun e => v e + v' e) = dt u v + dt u v' := by
  simp only [dt, mul_add, Finset.sum_add_distrib]
theorem dt_smul_right (u v : Vec) (a : ℝ) : dt u (fun e => a * v e) = a * dt u v := by
  simp only [dt, Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
theorem dt_smul_left (u v : Vec) (a : ℝ) : dt (fun e => a * u e) v = a * dt u v := by
  simp only [dt, Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
theorem dt_fsum_right {ι : Type*} (V : Finset ι) (u : Vec) (w : ι → ℝ) (D : ι → Vec) :
    dt u (fun e => ∑ v ∈ V, w v * D v e) = ∑ v ∈ V, w v * dt u (D v) := by
  simp only [dt, Finset.mul_sum]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun e _ => by ring
theorem dt_fsum_left {ι : Type*} (V : Finset ι) (u : Vec) (w : ι → ℝ) (D : ι → Vec) :
    dt (fun e => ∑ v ∈ V, w v * D v e) u = ∑ v ∈ V, w v * dt (D v) u := by
  rw [dt_comm, dt_fsum_right]; exact Finset.sum_congr rfl fun v _ => by rw [dt_comm]

theorem mv_add (u u' : Vec) (M : Fin 64 → Fin 64 → ℝ) : mv (fun e => u e + u' e) M = fun f => mv u M f + mv u' M f := by
  funext f; simp only [mv, add_mul, Finset.sum_add_distrib]

theorem mv_smul (u : Vec) (a : ℝ) (M : Fin 64 → Fin 64 → ℝ) : mv (fun e => a * u e) M = fun f => a * mv u M f := by
  funext f; simp only [mv, Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring

theorem mv_fsum {ι : Type*} (V : Finset ι) (w : ι → ℝ) (D : ι → Vec) (M : Fin 64 → Fin 64 → ℝ) :
    mv (fun e => ∑ v ∈ V, w v * D v e) M = fun f => ∑ v ∈ V, w v * mv (D v) M f := by
  funext f; simp only [mv, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun e _ => by ring

theorem hd_add (g u u' : Vec) : hd g (fun e => u e + u' e) = fun e => hd g u e + hd g u' e := by funext e; simp only [hd]; ring
theorem hd_smul (g u : Vec) (a : ℝ) : hd g (fun e => a * u e) = fun e => a * hd g u e := by funext e; simp only [hd]; ring
theorem hd_fsum {ι : Type*} (V : Finset ι) (g : Vec) (w : ι → ℝ) (D : ι → Vec) :
    hd g (fun e => ∑ v ∈ V, w v * D v e) = fun e => ∑ v ∈ V, w v * hd g (D v) e := by
  funext e; simp only [hd, Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring

/-- LN direction difference: `ln0 x − ln0 κ = c · P + ρ · Δ` when `cent x = P + Δ`, `P = cent κ`. -/
theorem ln_diff (κ x Δ : Vec) (hx : X.cent x = fun e => X.cent κ e + Δ e) :
    (fun e => X.ln0 lnEps x e - X.ln0 lnEps κ e) =
      fun e => (1 / X.sig lnEps x - 1 / X.sig lnEps κ) * X.cent κ e + (1 / X.sig lnEps x) * Δ e := by
  funext e; simp only [X.ln0]; rw [hx]; ring

/-- The bilinear form, expanded along `z = c P + ρ Δ` on both sides. -/
theorem Bf_expand (g : Vec) (Mq Mk : Fin 64 → Fin 64 → ℝ) (cq ρq ck ρk : ℝ) (Pq Pk : Vec) {ι κ : Type*} (Vq : Finset ι)
    (Vk : Finset κ) (wq : ι → ℝ) (wk : κ → ℝ) (Dq : ι → Vec) (Dk : κ → Vec) :
    Bf g Mq Mk (fun e => cq * Pq e + ρq * ∑ v ∈ Vq, wq v * Dq v e) (fun e => ck * Pk e + ρk * ∑ w ∈ Vk, wk w * Dk w e) =
      cq * ck * Bf g Mq Mk Pq Pk + cq * ρk * ∑ w ∈ Vk, wk w * Bf g Mq Mk Pq (Dk w) +
      ρq * ck * ∑ v ∈ Vq, wq v * Bf g Mq Mk (Dq v) Pk + ρq * ρk * ∑ v ∈ Vq, ∑ w ∈ Vk, wq v * wk w * Bf g Mq Mk (Dq v) (Dk w) := by
  simp only [Bf]
  rw [hd_add, mv_add, hd_smul, mv_smul, hd_smul, mv_smul, hd_fsum, mv_fsum]
  rw [hd_add, mv_add, hd_smul, mv_smul, hd_smul, mv_smul, hd_fsum, mv_fsum]
  rw [dt_add_left, dt_add_right, dt_add_right, dt_smul_left, dt_smul_left, dt_smul_left, dt_smul_left,
    dt_smul_right, dt_smul_right, dt_smul_right, dt_smul_right, dt_fsum_right, dt_fsum_left, dt_fsum_left]
  simp only [dt_fsum_right, Finset.mul_sum]
  ring_nf

/-- The score gap decomposition. `ell y = g ⊙ ln0 y + b`. -/
theorem gap_decomp (g b : Vec) (Mq Mk : Fin 64 → Fin 64 → ℝ) (κq xq κk xk qM : Vec) :
    let ell := fun y : Vec => fun e => g e * X.ln0 lnEps y e + b e
    let zq := fun e => X.ln0 lnEps xq e - X.ln0 lnEps κq e
    let zk := fun e => X.ln0 lnEps xk e - X.ln0 lnEps κk e
    dt (mv (ell xq) Mq) (mv (ell xk) Mk) - dt qM (mv (ell κk) Mk) =
      dt (fun f => mv (ell κq) Mq f - qM f) (mv (ell κk) Mk) + dt (wvec g Mk (mv (ell κq) Mq)) zk +
        dt zq (wvec g Mq (mv (ell κk) Mk)) + Bf g Mq Mk zq zk := by
  intro ell zq zk
  have hx : ∀ (x κ : Vec) (M : Fin 64 → Fin 64 → ℝ),
      mv (ell x) M = fun f => mv (ell κ) M f + mv (hd g (fun e => X.ln0 lnEps x e - X.ln0 lnEps κ e)) M f := by
    intro x κ M; rw [← mv_add]; congr 1; funext e; simp only [ell, hd]; ring
  rw [hx xq κq Mq, hx xk κk Mk, dt_add_left, dt_add_right, dt_add_right, dt_sub_left, dt_mv_hd, dt_comm (mv (hd g _) Mq) (mv (ell κk) Mk),
    dt_mv_hd, dt_comm _ zq]
  simp only [Bf, zq, zk]
  ring

theorem iv_mem_sub {x y : ℝ} {I J : Iv} (hx : Iv.mem P x I) (hy : Iv.mem P y J) : Iv.mem P (x - y) ⟨I.lo - J.hi, I.hi - J.lo⟩ := by
  obtain ⟨a1, a2⟩ := hx; obtain ⟨a3, a4⟩ := hy
  constructor <;> simp only [Int.cast_sub, sub_div] <;> linarith

theorem iv_mem_addI {x y : ℝ} {I J : Iv} (hx : Iv.mem P x I) (hy : Iv.mem P y J) : Iv.mem P (x + y) ⟨I.lo + J.lo, I.hi + J.hi⟩ :=
  ProvedX.iv_mem_add hx hy

/-- Soundness of the pair interval (`L2BCheck.pairIv`), from per-term facts. -/
theorem pairIv_sound {ι κ : Type*} (j : ℕ) (hq hk : AH) (bq bk : VH) (lq lk Lq Lk : ℤ) (qs : QS) (ks : KS)
    (g : Vec) (Mq Mk : Fin 64 → Fin 64 → ℝ) (Pq Pk Qv Kv qM : Vec) (Vq : Finset ι) (Vk : Finset κ) (wq : ι → ℝ) (wk : κ → ℝ)
    (Dq : ι → Vec) (Dk : κ → Vec) (sq sk sκq sκk : ℝ)
    (hVk0 : j = 0 → Vk = ∅)
    (hSTR : Iv.mem P (dt (fun f => Qv f - qM f) Kv) (bdot hq.qm hk.kv))
    (hN0 : Iv.mem P (dt (wvec g Mk Qv) Pk) (bdot hq.wk hk.pkR))
    (hM0 : Iv.mem P (dt Pq (wvec g Mq Kv)) (bdot hq.pkF hk.wq))
    (hGkk : Iv.mem P (Bf g Mq Mk Pq Pk) (bdot hq.aq hk.ak))
    (hK : j ≠ 0 → ∀ w ∈ Vk, ((qs.tkl - (bdot hq.wk bk.pvR).hi : ℤ) : ℝ) / 2 ^ P ≤ dt (wvec g Mk Qv) (Dk w) ∧
      dt (wvec g Mk Qv) (Dk w) ≤ ((qs.tkh - (bdot hq.wk bk.pvR).lo : ℤ) : ℝ) / 2 ^ P)
    (hQ : ∀ v ∈ Vq, ((ks.tql - (bdot bq.pvF hk.wq).hi : ℤ) : ℝ) / 2 ^ P ≤ dt (Dq v) (wvec g Mq Kv) ∧
      dt (Dq v) (wvec g Mq Kv) ≤ ((ks.tqh - (bdot bq.pvF hk.wq).lo : ℤ) : ℝ) / 2 ^ P)
    (hX1 : j ≠ 0 → ∀ v ∈ Vq, ∀ w ∈ Vk,
      ((ks.m1l + ks.m2l + qs.m3l + (bdot bq.aqv bk.akv).lo : ℤ) : ℝ) / 2 ^ P ≤ Bf g Mq Mk (Dq v) (Dk w) ∧
      Bf g Mq Mk (Dq v) (Dk w) ≤ ((ks.m1h + ks.m2h + qs.m3h + (bdot bq.aqv bk.akv).hi : ℤ) : ℝ) / 2 ^ P)
    (hX2 : ∀ v ∈ Vq, ((ks.g2l - (bdot bq.aqv hk.ak).hi : ℤ) : ℝ) / 2 ^ P ≤ Bf g Mq Mk (Dq v) Pk ∧
      Bf g Mq Mk (Dq v) Pk ≤ ((ks.g2h - (bdot bq.aqv hk.ak).lo : ℤ) : ℝ) / 2 ^ P)
    (hX3 : j ≠ 0 → ∀ w ∈ Vk, ((qs.gkl - (bdot hq.aq bk.akv).hi : ℤ) : ℝ) / 2 ^ P ≤ Bf g Mq Mk Pq (Dk w) ∧
      Bf g Mq Mk Pq (Dk w) ≤ ((qs.gkh - (bdot hq.aq bk.akv).lo : ℤ) : ℝ) / 2 ^ P)
    (hwq : ∀ v ∈ Vq, 0 ≤ wq v) (hWq : ∑ v ∈ Vq, wq v ≤ (lq : ℝ) / 2 ^ P) (hlq : 0 ≤ lq)
    (hwk : ∀ w ∈ Vk, 0 ≤ wk w) (hWk : ∑ w ∈ Vk, wk w ≤ (lk : ℝ) / 2 ^ P) (hlk : 0 ≤ lk)
    (hsq : Iv.mem P sq ⟨Lq, hq.sup⟩) (hLq : 0 < Lq) (hsk : Iv.mem P sk ⟨Lk, hk.sup⟩) (hLk : 0 < Lk)
    (hsκq : Iv.mem P sκq ⟨hq.slo, hq.shi⟩) (hsloq : 0 < hq.slo) (hsκk : Iv.mem P sκk ⟨hk.slo, hk.shi⟩) (hslok : 0 < hk.slo) :
    Iv.mem P (dt (fun f => Qv f - qM f) Kv +
      ((dt (wvec g Mk Qv) Pk + ∑ w ∈ Vk, wk w * dt (wvec g Mk Qv) (Dk w)) / sk - dt (wvec g Mk Qv) Pk * (1 / sκk)) +
      ((dt Pq (wvec g Mq Kv) + ∑ v ∈ Vq, wq v * dt (Dq v) (wvec g Mq Kv)) / sq - dt Pq (wvec g Mq Kv) * (1 / sκq)) +
      ((∑ v ∈ Vq, ∑ w ∈ Vk, wq v * wk w * Bf g Mq Mk (Dq v) (Dk w)) * ((1 / sq) * (1 / sk)) +
       (∑ v ∈ Vq, wq v * Bf g Mq Mk (Dq v) Pk) * (1 / sq) * (1 / sk - 1 / sκk) +
       (∑ w ∈ Vk, wk w * Bf g Mq Mk Pq (Dk w)) * (1 / sk) * (1 / sq - 1 / sκq) +
       (1 / sq - 1 / sκq) * (1 / sk - 1 / sκk) * Bf g Mq Mk Pq Pk))
      (pairIv j hq bq lq hk bk lk Lq Lk qs ks) := by
  have hq0 := two_pow_P_pos
  -- reciprocals
  have rsk := recip_sound Lk hk.sup hLk sk hsk
  have rsq := recip_sound Lq hq.sup hLq sq hsq
  have isk := recip_sound hk.slo hk.shi hslok sκk hsκk
  have isq := recip_sound hq.slo hq.shi hsloq sκq hsκq
  have ck := iv_mem_sub rsk isk
  have cq := iv_mem_sub rsq isq
  -- leak sums
  have sumK : Iv.mem P (∑ w ∈ Vk, wk w * dt (wvec g Mk Qv) (Dk w))
      ⟨fdivP P (lk * (if j = 0 then 0 else min 0 (qs.tkl - (bdot hq.wk bk.pvR).hi))),
       cdivP P (lk * (if j = 0 then 0 else max 0 (qs.tkh - (bdot hq.wk bk.pvR).lo)))⟩ := by
    by_cases hj : j = 0
    · rw [hVk0 hj]; simp only [Finset.sum_empty, if_pos hj, mul_zero]; simp [Iv.mem, fdivP, cdivP]
    · simp only [if_neg hj]
      refine leak_sum_iv Vk wk _ lk _ _ hwk hWk (min_le_left _ _) (le_max_left _ _) fun w hw => ⟨?_, ?_⟩
      · refine le_trans ?_ (hK hj w hw).1; exact div_le_div_of_nonneg_right (Int.cast_le.2 (min_le_right _ _)) hq0.le
      · refine (hK hj w hw).2.trans ?_; exact div_le_div_of_nonneg_right (Int.cast_le.2 (le_max_right _ _)) hq0.le
  have sumQ : Iv.mem P (∑ v ∈ Vq, wq v * dt (Dq v) (wvec g Mq Kv))
      ⟨fdivP P (lq * min 0 (ks.tql - (bdot bq.pvF hk.wq).hi)), cdivP P (lq * max 0 (ks.tqh - (bdot bq.pvF hk.wq).lo))⟩ := by
    refine leak_sum_iv Vq wq _ lq _ _ hwq hWq (min_le_left _ _) (le_max_left _ _) fun v hv => ⟨?_, ?_⟩
    · refine le_trans ?_ (hQ v hv).1; exact div_le_div_of_nonneg_right (Int.cast_le.2 (min_le_right _ _)) hq0.le
    · refine (hQ v hv).2.trans ?_; exact div_le_div_of_nonneg_right (Int.cast_le.2 (le_max_right _ _)) hq0.le
  have sumT1 : Iv.mem P (∑ v ∈ Vq, ∑ w ∈ Vk, wq v * wk w * Bf g Mq Mk (Dq v) (Dk w))
      ⟨fdivP P ((if j = 0 then 0 else min 0 (ks.m1l + ks.m2l + qs.m3l + (bdot bq.aqv bk.akv).lo)) * cdivP P (lq * lk)),
       cdivP P ((if j = 0 then 0 else max 0 (ks.m1h + ks.m2h + qs.m3h + (bdot bq.aqv bk.akv).hi)) * cdivP P (lq * lk))⟩ := by
    rw [← Finset.sum_product']
    have hll : (∑ p ∈ Vq ×ˢ Vk, wq p.1 * wk p.2) ≤ ((cdivP P (lq * lk) : ℤ) : ℝ) / 2 ^ P := by
      rw [Finset.sum_product, ← Finset.sum_mul_sum]
      calc (∑ v ∈ Vq, wq v) * (∑ w ∈ Vk, wk w) ≤ ((lq : ℝ) / 2 ^ P) * ((lk : ℝ) / 2 ^ P) :=
            mul_le_mul hWq hWk (Finset.sum_nonneg hwk) (div_nonneg (by exact_mod_cast hlq) hq0.le)
        _ = ((lq * lk : ℤ) : ℝ) / 2 ^ P / 2 ^ P := by push_cast; ring
        _ ≤ _ := div_le_div_of_nonneg_right (ProvedX.le_cdivP P _) hq0.le
    have hll0 : 0 ≤ cdivP P (lq * lk) := by
      have := ProvedX.le_cdivP P (lq * lk)
      have h0 : (0 : ℝ) ≤ ((lq * lk : ℤ) : ℝ) / 2 ^ P := div_nonneg (by push_cast; positivity) hq0.le
      exact_mod_cast h0.trans this
    by_cases hj : j = 0
    · rw [hVk0 hj, Finset.product_empty]; simp only [Finset.sum_empty, if_pos hj, zero_mul]; simp [Iv.mem, fdivP, cdivP]
    · simp only [if_neg hj]
      have := leak_sum_iv (Vq ×ˢ Vk) (fun p => wq p.1 * wk p.2) (fun p => Bf g Mq Mk (Dq p.1) (Dk p.2)) (cdivP P (lq * lk)) _ _
        (fun p hp => mul_nonneg (hwq _ (Finset.mem_product.1 hp).1) (hwk _ (Finset.mem_product.1 hp).2)) hll
        (min_le_left 0 (ks.m1l + ks.m2l + qs.m3l + (bdot bq.aqv bk.akv).lo))
        (le_max_left 0 (ks.m1h + ks.m2h + qs.m3h + (bdot bq.aqv bk.akv).hi)) fun p hp => by
          obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
          refine ⟨le_trans ?_ (hX1 hj _ h1 _ h2).1, (hX1 hj _ h1 _ h2).2.trans ?_⟩
          · exact div_le_div_of_nonneg_right (Int.cast_le.2 (min_le_right _ _)) hq0.le
          · exact div_le_div_of_nonneg_right (Int.cast_le.2 (le_max_right _ _)) hq0.le
      rw [mul_comm (min _ _), mul_comm (max _ _)]
      exact this
  have sumT2 : Iv.mem P (∑ v ∈ Vq, wq v * Bf g Mq Mk (Dq v) Pk)
      ⟨fdivP P (lq * min 0 (ks.g2l - (bdot bq.aqv hk.ak).hi)), cdivP P (lq * max 0 (ks.g2h - (bdot bq.aqv hk.ak).lo))⟩ := by
    refine leak_sum_iv Vq wq _ lq _ _ hwq hWq (min_le_left _ _) (le_max_left _ _) fun v hv => ⟨?_, ?_⟩
    · refine le_trans ?_ (hX2 v hv).1; exact div_le_div_of_nonneg_right (Int.cast_le.2 (min_le_right _ _)) hq0.le
    · refine (hX2 v hv).2.trans ?_; exact div_le_div_of_nonneg_right (Int.cast_le.2 (le_max_right _ _)) hq0.le
  have sumT3 : Iv.mem P (∑ w ∈ Vk, wk w * Bf g Mq Mk Pq (Dk w))
      ⟨fdivP P (lk * (if j = 0 then 0 else min 0 (qs.gkl - (bdot hq.aq bk.akv).hi))),
       cdivP P (lk * (if j = 0 then 0 else max 0 (qs.gkh - (bdot hq.aq bk.akv).lo)))⟩ := by
    by_cases hj : j = 0
    · rw [hVk0 hj]; simp only [Finset.sum_empty, if_pos hj, mul_zero]; simp [Iv.mem, fdivP, cdivP]
    · simp only [if_neg hj]
      refine leak_sum_iv Vk wk _ lk _ _ hwk hWk (min_le_left _ _) (le_max_left _ _) fun w hw => ⟨?_, ?_⟩
      · refine le_trans ?_ (hX3 hj w hw).1; exact div_le_div_of_nonneg_right (Int.cast_le.2 (min_le_right _ _)) hq0.le
      · refine (hX3 hj w hw).2.trans ?_; exact div_le_div_of_nonneg_right (Int.cast_le.2 (le_max_right _ _)) hq0.le
  -- assemble
  have tK := iv_mem_sub (ratio_sound _ _ _ _ hLk _ _ (iv_mem_addI hN0 sumK) hsk) (ProvedX.iv_mem_mul hN0 isk)
  have tQ := iv_mem_sub (ratio_sound _ _ _ _ hLq _ _ (iv_mem_addI hM0 sumQ) hsq) (ProvedX.iv_mem_mul hM0 isq)
  have t1 := ProvedX.iv_mem_mul sumT1 (ProvedX.iv_mem_mul rsq rsk)
  have t2 := ProvedX.iv_mem_mul (ProvedX.iv_mem_mul sumT2 rsq) ck
  have t3 := ProvedX.iv_mem_mul (ProvedX.iv_mem_mul sumT3 rsk) cq
  have t4 := ProvedX.iv_mem_mul (ProvedX.iv_mem_mul cq ck) hGkk
  have all := iv_mem_addI (iv_mem_addI (iv_mem_addI hSTR tK) tQ) (iv_mem_addI (iv_mem_addI (iv_mem_addI t1 t2) t3) t4)
  have e1 : ∀ x : ℝ, x / sk = x * (1 / sk) := fun x => by ring
  have e2 : ∀ x : ℝ, x / sq = x * (1 / sq) := fun x => by ring
  unfold pairIv
  simp only
  convert all using 1
  simp only [Iv.mk.injEq]
  constructor <;> ring

end FiveAxioms.X.L2B
