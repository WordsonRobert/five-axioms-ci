import FiveAxioms.FC.KPack

/-! # FC7: computable atom chains

A seed's weight record `KW θ V` (packed canonical columns of the matrices read by `mkAtoms`, with their checks) gives
computable chains `uK`, `q1K`, `k1K`, `v1K`, `lRK`, `Q2K`, `qMK` built on the Kronecker product `vmK`. Under the
digit-bound checks `okA`, `okR` they equal the fields of `mkAtoms` (`q1_eq` … `qM_eq`), so a stage certificate can
evaluate a whole chain in one `decide` with no intermediate literals. -/

namespace FiveAxioms.FC.Kr

open Finset FiveAxioms.X FiveAxioms.FC.Tab FiveAxioms.FC.Ev FiveAxioms.FC

/-- a matrix given by packed canonical columns, with scale `2^s`. -/
structure KM {n m : ℕ} (M : Fin n → Fin m → ℚ) where
  PL : ℕ → ℕ
  QL : ℕ → ℕ
  s : ℕ
  hM : ∀ (a : Fin n) (f : Fin m), M a f = (wP KB n (PL f.val) (QL f.val) a.val : ℚ) / 2 ^ s
  hW : chkW n PL QL m = true

/-- `vmK` through a checked matrix. -/
def KM.mv {n m : ℕ} {M : Fin n → Fin m → ℚ} (W : KM M) (x : Fin n → Iv) : Fin m → Iv := vmK W.s x W.PL W.QL

theorem KM.mv_eq {n m : ℕ} (hn : n ≤ 64) {M : Fin n → Fin m → ℚ} (W : KM M) (x : Fin n → Iv) (hx : okV x = true) :
    (fun f => dotQ x (fun a => M a f)) = W.mv x := funext fun f => vmK_eq hn M W.s W.PL W.QL W.hM W.hW x hx f

/-- the weight record of a seed. -/
structure KW (θ : L3W 8 63 64) (V : Fin 64 → Fin 16 → ℚ) where
  q : KM θ.Wq
  k : KM θ.Wk
  v : KM θ.Wv
  o : KM θ.Wo
  q2 : KM θ.Wq2
  Vc : KM V
  Vr : KM (fun (k : Fin 16) (f : Fin 64) => V f k)

variable {θ : L3W 8 63 64} {V : Fin 64 → Fin 16 → ℚ} (w : KW θ V)

def uK (θ : L3W 8 63 64) (t : Fin 8) (k : Fin 63) : Fin 64 → Iv := ellI 64 θ.g θ.b (lnI 64 (e0I 64 θ t k)).n
def vaK (t : Fin 8) (k : Fin 63) : Fin 64 → Iv := w.v.mv (uK θ t k)
def v1K (t : Fin 8) (k : Fin 63) : Fin 64 → Iv := w.o.mv (vaK w t k)
def q1K (t : Fin 8) (k : Fin 63) : Fin 64 → Iv := w.q.mv (uK θ t k)
def k1K (t : Fin 8) (k : Fin 63) : Fin 64 → Iv := w.k.mv (uK θ t k)
def lRK (a b : Fin 8) (i : Fin 63) : LNI 64 := lnI 64 (fun e => Iv.add (e0I 64 θ b i e) (v1K w a (prv i) e))
def u2K (a b : Fin 8) (i : Fin 63) : Fin 64 → Iv := ellI 64 θ.g2 θ.b2 (lRK w a b i).n
def Q2K (a b : Fin 8) (i : Fin 63) : Fin 64 → Iv := fun f => mulQ (w.q2.mv (u2K w a b i) f) (1 / 8)
def dQK (qt : Fin 8 → Fin 64 → Iv) (qp : Fin 63 → Fin 64 → Iv) (a b : Fin 8) (i : Fin 63) : Fin 64 → Iv :=
  fun g => Iv.sub (Iv.sub (Q2K w a b i g) (qt b g)) (qp i g)
def coK (qt : Fin 8 → Fin 64 → Iv) (qp : Fin 63 → Fin 64 → Iv) (a b : Fin 8) (i : Fin 63) : Fin 16 → Iv :=
  w.Vc.mv (dQK w qt qp a b i)
def qMK (qt : Fin 8 → Fin 64 → Iv) (qp : Fin 63 → Fin 64 → Iv) (a b : Fin 8) (i : Fin 63) : Fin 64 → Iv :=
  fun f => Iv.add (Iv.add (qt b f) (qp i f)) (w.Vr.mv (coK w qt qp a b i) f)

/-- digit checks of the layer-1 chain at `(t, k)`. -/
def okA (t : Fin 8) (k : Fin 63) : Bool := okV (uK θ t k) && okV (vaK w t k)
/-- digit checks of the `Q2` chain at `(a, b, i)` (with `okA a (prv i)`). -/
def okR (a b : Fin 8) (i : Fin 63) : Bool := okA w a (prv i) && okV (u2K w a b i)
/-- digit checks of the `qM` chain. -/
def okM (qt : Fin 8 → Fin 64 → Iv) (qp : Fin 63 → Fin 64 → Iv) (a b : Fin 8) (i : Fin 63) : Bool :=
  okR w a b i && okV (dQK w qt qp a b i) && okV (coK w qt qp a b i)

section eqs

theorem u_eq (t : Fin 8) (k : Fin 63) : ellI 64 θ.g θ.b ((mkAtoms 64 θ V 8).l1 t k).n = uK θ t k := by
  rw [at_l1]; rfl

theorem q1_eq (t : Fin 8) (k : Fin 63) (h : okA w t k = true) : (mkAtoms 64 θ V 8).q1 t k = q1K w t k := by
  simp only [okA, Bool.and_eq_true] at h
  rw [at_q1, u_eq]; exact w.q.mv_eq (le_refl 64) _ h.1

theorem k1_eq (t : Fin 8) (k : Fin 63) (h : okA w t k = true) : (mkAtoms 64 θ V 8).k1 t k = k1K w t k := by
  simp only [okA, Bool.and_eq_true] at h
  rw [at_k1, u_eq]; exact w.k.mv_eq (le_refl 64) _ h.1

theorem v1_eq (t : Fin 8) (k : Fin 63) (h : okA w t k = true) : (mkAtoms 64 θ V 8).v1 t k = v1K w t k := by
  simp only [okA, Bool.and_eq_true] at h
  rw [at_v1, u_eq]
  have h1 : vmI (uK θ t k) θ.Wv = vaK w t k := w.v.mv_eq (le_refl 64) _ h.1
  rw [h1]; exact w.o.mv_eq (le_refl 64) _ h.2

theorem lR_eq (a b : Fin 8) (i : Fin 63) (h : okA w a (prv i) = true) : (mkAtoms 64 θ V 8).lR a b i = lRK w a b i := by
  rw [at_lR, v1_eq w a (prv i) h]; rfl

theorem Q2_eq (a b : Fin 8) (i : Fin 63) (h : okR w a b i = true) : (mkAtoms 64 θ V 8).Q2 a b i = Q2K w a b i := by
  simp only [okR, Bool.and_eq_true] at h
  rw [at_Q2, lR_eq w a b i h.1]
  have h2 : vmI (ellI 64 θ.g2 θ.b2 (lRK w a b i).n) θ.Wq2 = w.q2.mv (u2K w a b i) := w.q2.mv_eq (le_refl 64) _ h.2
  funext f; simp only [Q2K]; rw [← h2]

theorem qM_eq (qt : Fin 8 → Fin 64 → Iv) (qp : Fin 63 → Fin 64 → Iv) (ht : (mkAtoms 64 θ V 8).qtok = qt)
    (hp : (mkAtoms 64 θ V 8).qpos = qp) (a b : Fin 8) (i : Fin 63) (h : okM w qt qp a b i = true) :
    (mkAtoms 64 θ V 8).qM a b i = qMK w qt qp a b i := by
  simp only [okM, Bool.and_eq_true] at h
  rw [at_qM]; simp only [ht, hp, Q2_eq w a b i h.1.1]
  have h1 : (fun k => dotQ (dQK w qt qp a b i) (fun g => V g k)) = coK w qt qp a b i :=
    w.Vc.mv_eq (le_refl 64) _ h.1.2
  have h2 : (fun f => dotQ (coK w qt qp a b i) (fun k => V f k)) = w.Vr.mv (coK w qt qp a b i) :=
    w.Vr.mv_eq (by norm_num) _ h.2
  funext f; simp only [qMK]
  show _ = Iv.add _ (w.Vr.mv (coK w qt qp a b i) f)
  rw [← h2, ← h1]; rfl

end eqs

theorem sumI_swap {m n : ℕ} (X : Fin m → Fin n → Iv) :
    sumI (fun a => sumI fun i => X a i) = sumI (fun i => sumI fun a => X a i) := by
  simp only [sumI]; congr 1 <;> exact Finset.sum_comm

/-- `qpos` from the per-position sums of `Q2`. -/
theorem qpos_of (i : Fin 63) (Sp : Fin 64 → Iv)
    (hS : ∀ f, sumI (fun a => sumI fun b => (mkAtoms 64 θ V 8).Q2 a b i f) = Sp f) :
    (mkAtoms 64 θ V 8).qpos i = fun f => mulQ (Sp f) (1 / (((8 : ℕ) : ℚ) * ((8 : ℕ) : ℚ))) := by
  rw [at_qpos]; funext f; rw [hS]

/-- `qtok` from the per-position partial sums `St i b = ∑_a Q2 a b i`. -/
theorem qtok_of (St : Fin 63 → Fin 8 → Fin 64 → Iv)
    (hS : ∀ i b f, sumI (fun a => (mkAtoms 64 θ V 8).Q2 a b i f) = St i b f) (b : Fin 8) :
    (mkAtoms 64 θ V 8).qtok b = fun f => Iv.sub (mulQ (sumI fun i => St i b f) (1 / (((8 : ℕ) : ℚ) * ((63 : ℕ) : ℚ))))
      (mulQ (sumI fun b' => sumI fun i => St i b' f) (1 / (((8 : ℕ) : ℚ) * ((8 : ℕ) : ℚ) * ((63 : ℕ) : ℚ)))) := by
  rw [at_qtok]; funext f
  have e1 : sumI (fun a => sumI fun i => (mkAtoms 64 θ V 8).Q2 a b i f) = sumI fun i => St i b f := by
    rw [sumI_swap (fun a i => (mkAtoms 64 θ V 8).Q2 a b i f)]; simp only [hS]
  have e2 : sumI (fun a => sumI fun b' => sumI fun i => (mkAtoms 64 θ V 8).Q2 a b' i f) =
      sumI fun b' => sumI fun i => St i b' f := by
    rw [sumI_swap (fun a b' => sumI fun i => (mkAtoms 64 θ V 8).Q2 a b' i f)]
    congr 1; funext b'
    rw [sumI_swap (fun a i => (mkAtoms 64 θ V 8).Q2 a b' i f)]; simp only [hS]
  rw [e1, e2]


/-- `atomsOK` from the chain checks. -/
theorem atomsOK_of (h1 : ∀ t k, 0 < (lnI 64 (e0I 64 θ t k)).sg.lo)
    (h2 : ∀ a b i, okA w a (prv i) = true ∧ 0 < (lRK w a b i).sg.lo) : atomsOK (mkAtoms 64 θ V 8) = true := by
  simp only [atomsOK, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun t k => by rw [at_l1]; exact h1 t k, fun a b i => by rw [lR_eq w a b i (h2 a b i).1]; exact (h2 a b i).2⟩


/-- packed `±` parts of column `f` of an integer matrix list (reversed rows, as `wP` reads them). -/
def colP (L : List (List ℤ)) (n f : ℕ) : ℕ := pkN (fun j : Fin n => ((L.getD (n - 1 - j.val) []).getD f 0).toNat)
def colQ (L : List (List ℤ)) (n f : ℕ) : ℕ := pkN (fun j : Fin n => (-((L.getD (n - 1 - j.val) []).getD f 0)).toNat)

/-- entry bound of an integer matrix list. -/
def boundL (L : List (List ℤ)) (n m : ℕ) : Bool := decide (∀ a : Fin n, ∀ f : Fin m, ((L.getD a.val []).getD f.val 0).natAbs ≤ KC)

theorem wP_col (L : List (List ℤ)) (n m : ℕ) (hb : boundL L n m = true) (a : Fin n) (f : Fin m) :
    wP KB n (colP L n f.val) (colQ L n f.val) a.val = (L.getD a.val []).getD f.val 0 := by
  simp only [boundL, decide_eq_true_eq] at hb
  have lt : ∀ y : ℕ, y ≤ KC → y < KB := fun y hy => lt_of_le_of_lt hy (by decide)
  have hj : n - 1 - a.val < n := by omega
  have e : n - 1 - (n - 1 - a.val) = a.val := by omega
  simp only [wP, colP, colQ]
  have h1 := dg_pkN (fun j : Fin n => ((L.getD (n - 1 - j.val) []).getD f.val 0).toNat)
    (fun j => lt _ (by have := hb ⟨n - 1 - j.val, by omega⟩ f; simp only at this; omega)) ⟨n - 1 - a.val, hj⟩
  have h2 := dg_pkN (fun j : Fin n => (-((L.getD (n - 1 - j.val) []).getD f.val 0)).toNat)
    (fun j => lt _ (by have := hb ⟨n - 1 - j.val, by omega⟩ f; simp only at this; omega)) ⟨n - 1 - a.val, hj⟩
  simp only [e] at h1 h2
  rw [h1, h2]; omega

/-- a checked matrix from an integer matrix list with scale `2^s`. -/
def KM.ofList {n m : ℕ} (M : Fin n → Fin m → ℚ) (L : List (List ℤ)) (s : ℕ)
    (hM : ∀ (a : Fin n) (f : Fin m), M a f = ((L.getD a.val []).getD f.val 0 : ℚ) / 2 ^ s) (hb : boundL L n m = true)
    (hW : chkW n (colP L n) (colQ L n) m = true) : KM M :=
  ⟨colP L n, colQ L n, s, fun a f => by rw [hM a f, wP_col L n m hb a f], hW⟩

/-- transpose of an integer matrix list (`m` columns). -/
def trL (L : List (List ℤ)) (m : ℕ) : List (List ℤ) := (List.range m).map fun k => L.map fun row => row.getD k 0

/-! literal interval vectors as integer pairs -/

def ivl (L : List (ℤ × ℤ)) (k : ℕ) : Iv := ⟨(L.getD k (0, 0)).1, (L.getD k (0, 0)).2⟩
def ivl2 (L : List (List (ℤ × ℤ))) (a k : ℕ) : Iv := ivl (L.getD a []) k

/-- linear-time transpose of an integer matrix list with `m` columns (short rows padded with 0). -/
def trZ (L : List (List ℤ)) (m : ℕ) : List (List ℤ) :=
  L.foldr (fun row acc => List.zipWith List.cons (row ++ List.replicate (m - row.length) 0) acc) (List.replicate m [])

/-- packed reversed columns (`±` parts), computed by one transpose. -/
def colsP (L : List (List ℤ)) (m : ℕ) : List ℕ := (trZ L m).map fun col => packL KB (col.reverse.map Int.toNat)
def colsQ (L : List (List ℤ)) (m : ℕ) : List ℕ := (trZ L m).map fun col => packL KB (col.reverse.map fun x => (-x).toNat)

/-- a checked matrix from any packed columns, with the entries checked against the integer list (`hc`). -/
def KM.ofCheck {n m : ℕ} (M : Fin n → Fin m → ℚ) (L : List (List ℤ)) (s : ℕ) (PL QL : ℕ → ℕ)
    (hM : ∀ (a : Fin n) (f : Fin m), M a f = ((L.getD a.val []).getD f.val 0 : ℚ) / 2 ^ s)
    (hc : ∀ (a : Fin n) (f : Fin m), wP KB n (PL f.val) (QL f.val) a.val = (L.getD a.val []).getD f.val 0)
    (hW : chkW n PL QL m = true) : KM M :=
  ⟨PL, QL, s, fun a f => by rw [hM a f, hc a f], hW⟩

end FiveAxioms.FC.Kr
