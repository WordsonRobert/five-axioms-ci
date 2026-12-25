import FiveAxioms.FC.EIv
import FiveAxioms.FC.Tail

/-! # FC6: interval forward pass of the network's layer 1 and of M′₂ (the intermediates of FC-DEF-E)

Stages of the evaluator `E_s` (FC6_DESIGN §12), each with its enclosure lemma against the exact semantics of `FCDefs`:
LayerNorm (`lnI`), point-matrix products (`vmI`), the LN affine (`ellI`), causal softmax rows (`csmI`), the per-atom layer-1
quantities and M′₂'s query grid (`Atoms`), and the per-context forward pass (`Fwd`). Data-dependent positivity conditions
(softmax denominators, σ) are not proved: they are Boolean flags that `E_s` checks, falling back to a weight-only bound. -/

open Finset

namespace FiveAxioms.FC.Ev

open FiveAxioms.X FiveAxioms.FC.Tab FiveAxioms.ProvedX

variable {P : ℕ}

/-- memoised function (an array in compiled code; equal to `f`). -/
def memo1 {α : Type} {n : ℕ} (f : Fin n → α) : Fin n → α :=
  let A := Array.ofFn f
  fun i => if h : i.val < A.size then A[i.val] else f i

theorem memo1_eq {α : Type} {n : ℕ} (f : Fin n → α) (i : Fin n) : memo1 f i = f i := by
  simp only [memo1]; split_ifs with h
  · simp [Array.getElem_ofFn]
  · rfl

def vmem (P : ℕ) {n : ℕ} (x : Fin n → ℝ) (I : Fin n → Iv) : Prop := ∀ e, Iv.mem P (x e) (I e)

/-! ## LayerNorm -/

structure LNI (d : ℕ) where
  c : Fin d → Iv
  sg : Iv
  n : Fin d → Iv

def epsI (P : ℕ) : Iv := ofQ P (1 / 100000)
def sqrtI (P : ℕ) (I : Iv) : Iv := Iv.sqrt P (posI I)

def lnI (P : ℕ) {d : ℕ} (h : Fin d → Iv) : LNI d :=
  let mu := mulQ (sumI h) (1 / (d : ℚ))
  let c := fun e => Iv.sub (h e) mu
  let var := mulQ (sumI fun e => sqI P (c e)) (1 / (d : ℚ))
  let sg := sqrtI P (Iv.add var (epsI P))
  ⟨c, sg, fun e => divI P (c e) sg⟩

theorem mem_sqrtI {x : ℝ} {I : Iv} (h : Iv.mem P x I) (hx : 0 ≤ x) : Iv.mem P (Real.sqrt x) (sqrtI P I) := by
  have := iv_mem_sqrt (mem_posI h) (le_max_right _ _); rwa [max_eq_left hx] at this

theorem mem_eps : Iv.mem P lnEps (epsI P) := by
  have := mem_ofQ (P := P) (1 / 100000); rw [show lnEps = ((1 / 100000 : ℚ) : ℝ) by norm_num [lnEps]]; exact this

theorem mean_eq {d : ℕ} (x : Fin d → ℝ) : X.mean x = (∑ e, x e) * ((1 / (d : ℚ) : ℚ) : ℝ) := by
  simp only [X.mean]; push_cast; ring

theorem nrm_sq_eq {d : ℕ} (x : Fin d → ℝ) : X.nrm x ^ 2 = ∑ e, x e ^ 2 := by
  simp only [X.nrm]; rw [Real.sq_sqrt (Finset.sum_nonneg fun e _ => sq_nonneg _)]

theorem mem_lnI_c {d : ℕ} {x : Fin d → ℝ} {h : Fin d → Iv} (hx : vmem P x h) : vmem P (cent x) (lnI P h).c := by
  intro e; simp only [lnI, cent]
  exact iv_mem_sub (hx e) (by rw [mean_eq]; exact mem_mulQ (mem_sumI _ _ hx) _)

theorem mem_lnI_sg {d : ℕ} {x : Fin d → ℝ} {h : Fin d → Iv} (hx : vmem P x h) : Iv.mem P (sig lnEps x) (lnI P h).sg := by
  have hc := mem_lnI_c hx
  simp only [lnI] at hc ⊢; simp only [sig]
  have hv : X.nrm (cent x) ^ 2 / d = (∑ e, cent x e ^ 2) * ((1 / (d : ℚ) : ℚ) : ℝ) := by
    rw [nrm_sq_eq]; push_cast; ring
  refine mem_sqrtI ?_ (add_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (by norm_num [lnEps]))
  rw [hv]; exact iv_mem_add (mem_mulQ (mem_sumI _ _ fun e => mem_sqI (hc e)) _) mem_eps

theorem mem_lnI_n {d : ℕ} {x : Fin d → ℝ} {h : Fin d → Iv} (hx : vmem P x h) (hpos : 0 < (lnI P h).sg.lo) :
    vmem P (ln0 lnEps x) (lnI P h).n := by
  intro e; simp only [ln0]
  exact mem_divI (mem_lnI_c hx e) (mem_lnI_sg hx) hpos

/-! ## point matrices, LN affine -/

def vmI {d : ℕ} (x : Fin d → Iv) (M : Fin d → Fin d → ℚ) : Fin d → Iv := fun f => dotQ x (fun a => M a f)

theorem mem_vmI {d : ℕ} {x : Fin d → ℝ} {I : Fin d → Iv} (hx : vmem P x I) (M : Fin d → Fin d → ℚ) : vmem P (vm x M) (vmI I M) :=
  fun _ => mem_dotQ _ _ _ hx

def ellI (P : ℕ) {d : ℕ} (g b : Fin d → ℚ) (n : Fin d → Iv) : Fin d → Iv := fun e => Iv.add (mulQ (n e) (g e)) (ofQ P (b e))

theorem mem_ellI {d : ℕ} (g b : Fin d → ℚ) {x : Fin d → ℝ} {n : Fin d → Iv} (hx : vmem P x n) :
    vmem P (fun e => (g e : ℝ) * x e + b e) (ellI P g b n) := fun e => by
  show Iv.mem P ((g e : ℝ) * x e + b e) _; rw [mul_comm]; exact iv_mem_add (mem_mulQ (hx e) _) (mem_ofQ _)

/-! ## causal softmax row -/

/-- row maximum of the upper ends over the keys `j ≤ i`. -/
def rowMax {T : ℕ} (s : Fin T → Iv) (i : Fin T) : ℤ := ((Finset.univ.filter (· ≤ i)).image fun j => (s j).hi).max' (by
  exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ i, le_refl i⟩)⟩)

def csmE (P : ℕ) {T : ℕ} (s : Fin T → Iv) (i : Fin T) : Fin T → Iv := fun j =>
  if j ≤ i then expI P ⟨(s j).lo - rowMax s i, (s j).hi - rowMax s i⟩ else ⟨0, 0⟩

def csmTot (P : ℕ) {T : ℕ} (s : Fin T → Iv) (i : Fin T) : Iv := sumI (csmE P s i)

def csmI (P : ℕ) {T : ℕ} (s : Fin T → Iv) (i : Fin T) : Fin T → Iv :=
  let e := memo1 (csmE P s i); let t := csmTot P s i
  fun j => if j ≤ i then divI P (e j) t else ⟨0, 0⟩

theorem csm_shift {T : ℕ} (s : Fin T → Fin T → ℝ) (i j : Fin T) (c : ℝ) :
    csm s i j = if j ≤ i then Real.exp (s i j - c) / ∑ j', (if j' ≤ i then Real.exp (s i j' - c) else 0) else 0 := by
  simp only [csm]; split_ifs with h
  · rw [← Finset.sum_filter]
    have e1 : ∀ j', Real.exp (s i j' - c) = Real.exp (s i j') * Real.exp (-c) := fun j' => by rw [sub_eq_add_neg, Real.exp_add]
    simp only [e1, ← Finset.sum_mul]; rw [mul_div_mul_right _ _ (Real.exp_pos _).ne']
  · rfl

theorem mem_csmE {T : ℕ} (s : Fin T → Fin T → ℝ) (S : Fin T → Iv) (i : Fin T) (hs : ∀ j, j ≤ i → Iv.mem P (s i j) (S j)) (j : Fin T) :
    Iv.mem P (if j ≤ i then Real.exp (s i j - (rowMax S i : ℝ) / 2 ^ P) else 0) (csmE P S i j) := by
  simp only [csmE]; split_ifs with h
  · refine mem_expI ?_
    obtain ⟨h1, h2⟩ := hs j h
    constructor <;> push_cast <;> rw [sub_div] <;> linarith
  · simp [Iv.mem]

theorem mem_csmI {T : ℕ} (s : Fin T → Fin T → ℝ) (S : Fin T → Iv) (i : Fin T) (hs : ∀ j, j ≤ i → Iv.mem P (s i j) (S j))
    (hpos : 0 < (csmTot P S i).lo) : vmem P (csm s i) (csmI P S i) := by
  intro j
  rw [csm_shift s i j ((rowMax S i : ℝ) / 2 ^ P)]
  simp only [csmI, memo1_eq]
  split_ifs with h
  · have he := mem_csmE s S i hs j
    simp only [h, ↓reduceIte] at he
    exact mem_divI he (mem_sumI _ _ (mem_csmE s S i hs)) hpos
  · simp [Iv.mem]

end FiveAxioms.FC.Ev

/-! # FC6: atoms and per-context forward pass of the FC-DEF-E evaluator, with enclosure lemmas

`mkAtoms` (once per seed): LN1 outputs `u`, layer-1 query/key/value vectors per (token, position), and M′₂'s query `qM2` per atom
`(a, b, i)` (read-off grid `Q2`, `q_tok`, `q_pos`, rank-`r` correction with the stored `V`). `fwd` (per context): layer-1
attention `a1`, residual `h1`, LN2, keys and values, M′₂'s scores and attention, its residual `y = hM2`, `σ(y)` and the centred
readout `m_t`. Each is enclosed (under the positivity flags) by the exact quantity of `FCDefs` / `FC.Tail`. -/

open Finset

set_option linter.unusedSectionVars false

namespace FiveAxioms.FC.Ev

open FiveAxioms.X FiveAxioms.FC.Tab FiveAxioms.ProvedX FiveAxioms.FC

variable {P K T d r : ℕ}

def memo2 {α : Type} {m n : ℕ} (f : Fin m → Fin n → α) : Fin m → Fin n → α := memo1 fun a => memo1 (f a)
def memo3 {α : Type} {l m n : ℕ} (f : Fin l → Fin m → Fin n → α) : Fin l → Fin m → Fin n → α := memo1 fun a => memo2 (f a)

@[simp] theorem memo1_id {α : Type} {n : ℕ} (f : Fin n → α) : memo1 f = f := funext (memo1_eq f)
@[simp] theorem memo2_id {α : Type} {m n : ℕ} (f : Fin m → Fin n → α) : memo2 f = f := by simp [memo2]
@[simp] theorem memo3_id {α : Type} {l m n : ℕ} (f : Fin l → Fin m → Fin n → α) : memo3 f = f := by simp [memo3]
theorem memo2_eq {α : Type} {m n : ℕ} (f : Fin m → Fin n → α) (a : Fin m) (b : Fin n) : memo2 f a b = f a b := by simp

structure Atoms (K T d : ℕ) where
  l1 : Fin K → Fin T → LNI d
  q1 : Fin K → Fin T → Fin d → Iv
  k1 : Fin K → Fin T → Fin d → Iv
  v1 : Fin K → Fin T → Fin d → Iv
  lR : Fin K → Fin K → Fin T → LNI d
  Q2 : Fin K → Fin K → Fin T → Fin d → Iv
  qpos : Fin T → Fin d → Iv
  qtok : Fin K → Fin d → Iv
  qM : Fin K → Fin K → Fin T → Fin d → Iv

def e0I (P : ℕ) (θ : L3W K T d) (t : Fin K) (k : Fin T) : Fin d → Iv := fun e => ofQ P (θ.E t e + θ.P k e)

/-- `sqd` is the claimed `√d` (8 for `d = 64`). -/
def mkAtoms (P : ℕ) (θ : L3W K T d) (V : Fin d → Fin r → ℚ) (sqd : ℚ) : Atoms K T d :=
  let l1 := memo2 fun t k => lnI P (e0I P θ t k)
  let u := memo2 fun t k => memo1 (ellI P θ.g θ.b (l1 t k).n)
  let v1 := memo2 fun t k => memo1 (vmI (memo1 (vmI (u t k) θ.Wv)) θ.Wo)
  let lR := memo3 fun a b i => lnI P (fun e => Iv.add (e0I P θ b i e) (v1 a (prv i) e))
  let Q2 := memo3 fun a b i => memo1 fun f => mulQ (vmI (memo1 (ellI P θ.g2 θ.b2 (lR a b i).n)) θ.Wq2 f) (1 / sqd)
  let qpos := memo2 fun i f => mulQ (sumI fun a => sumI fun b => Q2 a b i f) (1 / ((K : ℚ) * K))
  let qtok := memo2 fun b f => Iv.sub (mulQ (sumI fun a => sumI fun i => Q2 a b i f) (1 / ((K : ℚ) * T)))
    (mulQ (sumI fun a => sumI fun b' => sumI fun i => Q2 a b' i f) (1 / ((K : ℚ) * K * T)))
  let qM := memo3 fun a b i =>
    let co := memo1 fun k => dotQ (fun g => Iv.sub (Iv.sub (Q2 a b i g) (qtok b g)) (qpos i g)) (fun g => V g k)
    memo1 fun f => Iv.add (Iv.add (qtok b f) (qpos i f)) (dotQ co (fun k => V f k))
  ⟨l1, memo2 fun t k => memo1 (vmI (u t k) θ.Wq), memo2 fun t k => memo1 (vmI (u t k) θ.Wk), v1, lR, Q2, qpos, qtok, qM⟩

/-- atom positivity flags: every LN σ enclosure has a positive lower end. -/
def atomsOK (A : Atoms K T d) : Bool :=
  decide (∀ t : Fin K, ∀ k : Fin T, 0 < (A.l1 t k).sg.lo) && decide (∀ a b : Fin K, ∀ i : Fin T, 0 < (A.lR a b i).sg.lo)

section atoms
variable (θ : L3W K T d) (V : Fin d → Fin r → ℚ) (sqd : ℚ)

theorem mem_e0I (t : Fin K) (k : Fin T) : vmem P (θ.toL2W.e0 t k) (e0I P θ t k) := fun e => by
  have := mem_ofQ (P := P) (θ.E t e + θ.P k e); push_cast at this; exact this

theorem mem_u (hok : atomsOK (mkAtoms P θ V sqd) = true) (t : Fin K) (k : Fin T) :
    vmem P (θ.toL1W.u t k) (ellI P θ.g θ.b (lnI P (e0I P θ t k)).n) := by
  simp only [atomsOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  have h := hok.1 t k
  exact mem_ellI _ _ (mem_lnI_n (mem_e0I θ t k) (by simpa [mkAtoms] using h))

theorem mem_q1 (hok : atomsOK (mkAtoms P θ V sqd) = true) (t : Fin K) (k : Fin T) :
    vmem P (vm (θ.toL1W.u t k) θ.Wq) ((mkAtoms P θ V sqd).q1 t k) := by
  have := mem_vmI (mem_u θ V sqd hok t k) θ.Wq; simpa [mkAtoms] using this

theorem mem_k1 (hok : atomsOK (mkAtoms P θ V sqd) = true) (t : Fin K) (k : Fin T) :
    vmem P (vm (θ.toL1W.u t k) θ.Wk) ((mkAtoms P θ V sqd).k1 t k) := by
  have := mem_vmI (mem_u θ V sqd hok t k) θ.Wk; simpa [mkAtoms] using this

theorem mem_v1 (hok : atomsOK (mkAtoms P θ V sqd) = true) (t : Fin K) (k : Fin T) :
    vmem P (θ.toL2W.v1 t k) ((mkAtoms P θ V sqd).v1 t k) := by
  have := mem_vmI (mem_vmI (mem_u θ V sqd hok t k) θ.Wv) θ.Wo; simpa [mkAtoms, L2W.v1] using this

theorem mem_R1 (hok : atomsOK (mkAtoms P θ V sqd) = true) (a b : Fin K) (i : Fin T) :
    vmem P (θ.toL2W.R1 a b i) (fun e => Iv.add (e0I P θ b i e) ((mkAtoms P θ V sqd).v1 a (prv i) e)) := fun e =>
  iv_mem_add (mem_e0I θ b i e) (mem_v1 θ V sqd hok a (prv i) e)

theorem mem_Q2 (hsq : Real.sqrt d = sqd) (hok : atomsOK (mkAtoms P θ V sqd) = true) (a b : Fin K) (i : Fin T) :
    vmem P (θ.toL2W.Q2 a b i) ((mkAtoms P θ V sqd).Q2 a b i) := by
  intro f
  have hR := mem_R1 θ V sqd hok a b i
  have hl : 0 < (lnI P (fun e => Iv.add (e0I P θ b i e) ((mkAtoms P θ V sqd).v1 a (prv i) e))).sg.lo := by
    simp only [atomsOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    have h := hok.2 a b i; simpa [mkAtoms] using h
  have hn := mem_lnI_n hR hl
  have he : vmem P (θ.toL2W.ell (θ.toL2W.R1 a b i)) _ := mem_ellI θ.g2 θ.b2 hn
  have hv := mem_vmI he θ.Wq2 f
  have := mem_mulQ hv (1 / sqd)
  simp only [L2W.Q2]
  rw [div_eq_mul_one_div, hsq, show (1 : ℝ) / (sqd : ℝ) = ((1 / sqd : ℚ) : ℝ) by push_cast; ring]
  simpa [mkAtoms] using this

theorem mem_qpos (hsq : Real.sqrt d = sqd) (hok : atomsOK (mkAtoms P θ V sqd) = true) (i : Fin T) :
    vmem P (θ.toL2W.qpos i) ((mkAtoms P θ V sqd).qpos i) := by
  intro f
  have := mem_mulQ (mem_sumI _ _ fun a => mem_sumI _ _ fun b => mem_Q2 θ V sqd hsq hok a b i f) (1 / ((K : ℚ) * K))
  simp only [L2W.qpos]; rw [div_eq_mul_one_div, show (1 : ℝ) / ((K : ℝ) * K) = ((1 / ((K : ℚ) * K) : ℚ) : ℝ) by push_cast; ring]
  convert this using 1; simp [mkAtoms]

theorem mem_qtok (hsq : Real.sqrt d = sqd) (hok : atomsOK (mkAtoms P θ V sqd) = true) (b : Fin K) :
    vmem P (θ.toL2W.qtok b) ((mkAtoms P θ V sqd).qtok b) := by
  intro f
  have h1 := mem_mulQ (mem_sumI _ _ fun a => mem_sumI _ _ fun i => mem_Q2 θ V sqd hsq hok a b i f) (1 / ((K : ℚ) * T))
  have h2 := mem_mulQ (mem_sumI _ _ fun a => mem_sumI _ _ fun b' => mem_sumI _ _ fun i => mem_Q2 θ V sqd hsq hok a b' i f)
    (1 / ((K : ℚ) * K * T))
  have := iv_mem_sub h1 h2
  simp only [L2W.qtok]
  rw [div_eq_mul_one_div, div_eq_mul_one_div (∑ a, ∑ b', ∑ i, _),
    show (1 : ℝ) / ((K : ℝ) * T) = ((1 / ((K : ℚ) * T) : ℚ) : ℝ) by push_cast; ring,
    show (1 : ℝ) / ((K : ℝ) * K * T) = ((1 / ((K : ℚ) * K * T) : ℚ) : ℝ) by push_cast; ring]
  convert this using 1; simp [mkAtoms]

theorem mem_qM (hsq : Real.sqrt d = sqd) (hok : atomsOK (mkAtoms P θ V sqd) = true) (a b : Fin K) (i : Fin T) :
    vmem P (θ.qM2 V a b i) ((mkAtoms P θ V sqd).qM a b i) := by
  intro f
  have hQ := mem_Q2 θ V sqd hsq hok a b i
  have ht := mem_qtok θ V sqd hsq hok b
  have hp := mem_qpos θ V sqd hsq hok i
  have hco : ∀ k, Iv.mem P (∑ g, (θ.toL2W.Q2 a b i g - θ.toL2W.qtok b g - θ.toL2W.qpos i g) * (V g k : ℝ))
      (dotQ (fun g => Iv.sub (Iv.sub ((mkAtoms P θ V sqd).Q2 a b i g) ((mkAtoms P θ V sqd).qtok b g)) ((mkAtoms P θ V sqd).qpos i g))
        (fun g => V g k)) := fun k => mem_dotQ _ _ _ fun g => iv_mem_sub (iv_mem_sub (hQ g) (ht g)) (hp g)
  have := iv_mem_add (iv_mem_add (ht f) (hp f)) (mem_dotQ _ _ (fun k => V f k) hco)
  simp only [L3W.qM2]; convert this using 1; simp [mkAtoms]

end atoms

/-! ## per-context forward pass -/

structure Fwd (T d : ℕ) where
  a1 : Fin T → Fin T → Iv
  h1 : Fin T → Fin d → Iv
  l2 : Fin T → LNI d
  kx : Fin T → Fin d → Iv
  V2 : Fin T → Fin d → Iv
  sm : Fin T → Fin T → Iv
  am : Fin T → Fin T → Iv
  y : Fin T → Fin d → Iv
  ly : Fin T → LNI d

/-- rational readout direction `r_t = gf ⊙ (U_t − mean U)`. -/
def rTq (θ : L3W K T d) (t : Fin K) (e : Fin d) : ℚ := θ.gf e * (θ.U e t - (∑ z, θ.U e z) / K)

def s1I (P : ℕ) (A : Atoms K T d) (sqd : ℚ) (c : Fin T → Fin K) (i j : Fin T) : Iv := mulQ (dotI P (A.q1 (c i) i) (A.k1 (c j) j)) (1 / sqd)

def fwd (P : ℕ) (θ : L3W K T d) (A : Atoms K T d) (sqd : ℚ) (c : Fin T → Fin K) : Fwd T d :=
  let a1 := memo1 fun i => memo1 (csmI P (memo1 fun j => s1I P A sqd c i j) i)
  let h1 := memo1 fun j => memo1 fun e => Iv.add (e0I P θ (c j) j e) (dotI P (fun k => a1 j k) (fun k => A.v1 (c k) k e))
  let l2 := memo1 fun j => lnI P (h1 j)
  let u2 := memo1 fun j => memo1 (ellI P θ.g2 θ.b2 (l2 j).n)
  let kx := memo1 fun j => memo1 (vmI (u2 j) θ.Wk2)
  let V2 := memo1 fun j => memo1 (vmI (memo1 (vmI (u2 j) θ.Wv2)) θ.Wo2)
  let sm := memo1 fun i => memo1 fun j => dotI P (A.qM (c (prv i)) (c i) i) (kx j)
  let am := memo1 fun i => memo1 (csmI P (sm i) i)
  let y := memo1 fun i => memo1 fun e => Iv.add (h1 i e) (dotI P (fun j => am i j) (fun j => V2 j e))
  ⟨a1, h1, l2, kx, V2, sm, am, y, memo1 fun i => lnI P (y i)⟩

/-- readout `m_t = ∑_e r_t,e · ln0(y)_e`. -/
def mI (θ : L3W K T d) (F : Fwd T d) (i : Fin T) (t : Fin K) : Iv := dotQ (F.ly i).n (rTq θ t)

/-- per-context positivity flags (softmax denominators and LN σ). -/
def fwdOK (P : ℕ) (A : Atoms K T d) (sqd : ℚ) (c : Fin T → Fin K) (F : Fwd T d) : Bool :=
  decide (∀ i : Fin T, 0 < (csmTot P (fun j => s1I P A sqd c i j) i).lo) && decide (∀ j : Fin T, 0 < (F.l2 j).sg.lo) &&
    decide (∀ i : Fin T, 0 < (csmTot P (F.sm i) i).lo) && decide (∀ i : Fin T, 0 < (F.ly i).sg.lo)

section fwd
variable (θ : L3W K T d) (V : Fin d → Fin r → ℚ) (sqd : ℚ) (c : Fin T → Fin K)
  (hsq : Real.sqrt d = sqd) (hA : atomsOK (mkAtoms P θ V sqd) = true)
  (hF : fwdOK P (mkAtoms P θ V sqd) sqd c (fwd P θ (mkAtoms P θ V sqd) sqd c) = true)
include hsq hA hF

theorem fwdOK_parts : (∀ i : Fin T, 0 < (csmTot P (fun j => s1I P (mkAtoms P θ V sqd) sqd c i j) i).lo) ∧
    (∀ j : Fin T, 0 < ((fwd P θ (mkAtoms P θ V sqd) sqd c).l2 j).sg.lo) ∧
    (∀ i : Fin T, 0 < (csmTot P ((fwd P θ (mkAtoms P θ V sqd) sqd c).sm i) i).lo) ∧
    (∀ i : Fin T, 0 < ((fwd P θ (mkAtoms P θ V sqd) sqd c).ly i).sg.lo) := by
  simp only [fwdOK, Bool.and_eq_true, decide_eq_true_eq] at hF; exact ⟨hF.1.1.1, hF.1.1.2, hF.1.2, hF.2⟩

theorem mem_s1 (i j : Fin T) : Iv.mem P (θ.toL1W.score (c i) i (c j) j) (s1I P (mkAtoms P θ V sqd) sqd c i j) := by
  have := mem_mulQ (mem_dotI _ _ _ _ (mem_q1 θ V sqd hA (c i) i) (mem_k1 θ V sqd hA (c j) j)) (1 / sqd)
  simp only [L1W.score]
  rw [div_eq_mul_one_div, hsq, show (1 : ℝ) / (sqd : ℝ) = ((1 / sqd : ℚ) : ℝ) by push_cast; ring]
  exact this

theorem mem_a1 (i : Fin T) : vmem P (θ.toL1W.attn c i) ((fwd P θ (mkAtoms P θ V sqd) sqd c).a1 i) := by
  have := mem_csmI (fun i j => θ.toL1W.score (c i) i (c j) j) (fun j => s1I P (mkAtoms P θ V sqd) sqd c i j) i
    (fun j _ => mem_s1 θ V sqd c hsq hA hF i j) ((fwdOK_parts θ V sqd c hsq hA hF).1 i)
  intro j; have h := this j; simp only [fwd, memo1_id]
  exact h

theorem mem_h1 (j : Fin T) : vmem P (θ.toL2W.h1 c j) ((fwd P θ (mkAtoms P θ V sqd) sqd c).h1 j) := by
  intro e
  have := iv_mem_add (mem_e0I θ (c j) j e) (mem_dotI _ _ _ _ (mem_a1 θ V sqd c hsq hA hF j) (fun k => mem_v1 θ V sqd hA (c k) k e))
  simp only [L2W.h1]; convert this using 1; simp [fwd]

theorem mem_l2c (j : Fin T) : vmem P (cent (θ.toL2W.h1 c j)) ((fwd P θ (mkAtoms P θ V sqd) sqd c).l2 j).c := by
  have := mem_lnI_c (mem_h1 θ V sqd c hsq hA hF j); simpa [fwd] using this

theorem mem_s2 (j : Fin T) : Iv.mem P (sig lnEps (θ.toL2W.h1 c j)) ((fwd P θ (mkAtoms P θ V sqd) sqd c).l2 j).sg := by
  have := mem_lnI_sg (mem_h1 θ V sqd c hsq hA hF j); simpa [fwd] using this

theorem mem_n2 (j : Fin T) : vmem P (ln0 lnEps (θ.toL2W.h1 c j)) ((fwd P θ (mkAtoms P θ V sqd) sqd c).l2 j).n := by
  have h := (fwdOK_parts θ V sqd c hsq hA hF).2.1 j
  have := mem_lnI_n (mem_h1 θ V sqd c hsq hA hF j) (by simpa [fwd] using h); simpa [fwd] using this

theorem mem_u2 (j : Fin T) : vmem P (θ.toL2W.ell (θ.toL2W.h1 c j)) (ellI P θ.g2 θ.b2 ((fwd P θ (mkAtoms P θ V sqd) sqd c).l2 j).n) :=
  mem_ellI _ _ (mem_n2 θ V sqd c hsq hA hF j)

theorem mem_kx (j : Fin T) : vmem P (vm (θ.toL2W.ell (θ.toL2W.h1 c j)) θ.Wk2) ((fwd P θ (mkAtoms P θ V sqd) sqd c).kx j) := by
  have := mem_vmI (mem_u2 θ V sqd c hsq hA hF j) θ.Wk2; intro f; have h := this f; simp only [fwd, memo1_id] at h ⊢; exact h

theorem mem_V2 (j : Fin T) : vmem P (Vj θ c j) ((fwd P θ (mkAtoms P θ V sqd) sqd c).V2 j) := by
  have := mem_vmI (mem_vmI (mem_u2 θ V sqd c hsq hA hF j) θ.Wv2) θ.Wo2
  intro f; have h := this f; simp only [fwd, memo1_id] at h ⊢; exact h

theorem mem_sm (i j : Fin T) : Iv.mem P (θ.sM2 V c i j) ((fwd P θ (mkAtoms P θ V sqd) sqd c).sm i j) := by
  have := mem_dotI _ _ _ _ (mem_qM θ V sqd hsq hA (c (prv i)) (c i) i) (mem_kx θ V sqd c hsq hA hF j)
  simp only [L3W.sM2]; simpa [fwd] using this

theorem mem_am (i : Fin T) : vmem P (csm (θ.sM2 V c) i) ((fwd P θ (mkAtoms P θ V sqd) sqd c).am i) := by
  have := mem_csmI (θ.sM2 V c) ((fwd P θ (mkAtoms P θ V sqd) sqd c).sm i) i (fun j _ => mem_sm θ V sqd c hsq hA hF i j)
    ((fwdOK_parts θ V sqd c hsq hA hF).2.2.1 i)
  intro j; have h := this j; simp only [fwd, memo1_id] at h ⊢; exact h

theorem mem_y (i : Fin T) : vmem P (θ.hM2 V c i) ((fwd P θ (mkAtoms P θ V sqd) sqd c).y i) := by
  intro e
  have := iv_mem_add (mem_h1 θ V sqd c hsq hA hF i e)
    (mem_dotI _ _ _ _ (mem_am θ V sqd c hsq hA hF i) (fun j => mem_V2 θ V sqd c hsq hA hF j e))
  simp only [L3W.hM2]; convert this using 1 <;> simp [fwd, Vj]

theorem mem_lyc (i : Fin T) : vmem P (cent (θ.hM2 V c i)) ((fwd P θ (mkAtoms P θ V sqd) sqd c).ly i).c := by
  have := mem_lnI_c (mem_y θ V sqd c hsq hA hF i); simpa [fwd] using this

theorem mem_sy (i : Fin T) : Iv.mem P (sig lnEps (θ.hM2 V c i)) ((fwd P θ (mkAtoms P θ V sqd) sqd c).ly i).sg := by
  have := mem_lnI_sg (mem_y θ V sqd c hsq hA hF i); simpa [fwd] using this

theorem mem_m (i : Fin T) (t : Fin K) : Iv.mem P (mT θ V c i t) (mI θ (fwd P θ (mkAtoms P θ V sqd) sqd c) i t) := by
  have h := (fwdOK_parts θ V sqd c hsq hA hF).2.2.2 i
  have hn := mem_lnI_n (mem_y θ V sqd c hsq hA hF i) (by simpa [fwd] using h)
  have hn' : vmem P (ln0 lnEps (θ.hM2 V c i)) ((fwd P θ (mkAtoms P θ V sqd) sqd c).ly i).n := by
    intro e; have := hn e; simpa [fwd] using this
  have := mem_dotQ _ _ (rTq θ t) hn'
  have e : mT θ V c i t = ∑ e, ln0 lnEps (θ.hM2 V c i) e * ((rTq θ t e : ℚ) : ℝ) := by
    simp only [mT, ln0, rTq, rT, Finset.sum_div]; push_cast
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [e]; exact this

end fwd

end FiveAxioms.FC.Ev
