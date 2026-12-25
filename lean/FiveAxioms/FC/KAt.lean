import FiveAxioms.FC.KLit
import FiveAxioms.FC.EFwd

/-! # FC7: atom stages

* `vmI_kron`: a Kronecker stage `vmI x M = out` for a packed interval vector `x`, a dyadic matrix `M` given by packed
  canonical columns (`hM`), and a Bool check (`chkVm`).
* `at_*`: each field of `mkAtoms` restated through the earlier fields.
* `fwd_congr`, `fwdOK_congr`: the per-context forward pass reads only `q1`, `k1`, `v1`, `qM` of the atoms. -/

namespace FiveAxioms.FC.Kr

open FiveAxioms.X FiveAxioms.FC.Tab FiveAxioms.FC.Ev

/-- digit bound of the stage literals. -/
abbrev KC : ℕ := 2 ^ 90

theorem kc_ok (n : ℕ) (hn : n ≤ 64) : n * n * KC * KC < KB := by
  have : n * n ≤ 64 * 64 := Nat.mul_le_mul hn hn
  calc n * n * KC * KC ≤ 64 * 64 * KC * KC := by gcongr
    _ < KB := by decide

/-- the four packing checks of an input vector. -/
def pb4 (n U1 U2 U3 U4 : ℕ) : Bool := pbB KB n KC U1 && pbB KB n KC U2 && pbB KB n KC U3 && pbB KB n KC U4

/-- **Kronecker stage.** -/
theorem vmI_kron {n m : ℕ} (hn : n ≤ 64) (M : Fin n → Fin m → ℚ) (s : ℕ) (PL QL : ℕ → ℕ)
    (hM : ∀ (a : Fin n) (f : Fin m), M a f = (wP KB n (PL f.val) (QL f.val) a.val : ℚ) / 2 ^ s)
    (U1 U2 U3 U4 O1 O2 O3 O4 : ℕ) (hU : pb4 n U1 U2 U3 U4 = true)
    (hc : chkVm KB n KC s U1 U2 U3 U4 PL QL O1 O2 O3 O4 m = true) :
    ∀ f : Fin m, dotQ (fun e : Fin n => ivP KB U1 U2 U3 U4 e.val) (fun a => M a f) = ivP KB O1 O2 O3 O4 f.val := by
  intro f
  simp only [pb4, Bool.and_eq_true] at hU
  have h := chkVm_sound KB n KC KC s U1 U2 U3 U4 PL QL O1 O2 O3 O4 Nat.one_le_two_pow (kc_ok n hn)
    (pbB_sound hU.1.1.1) (pbB_sound hU.1.1.2) (pbB_sound hU.1.2) (pbB_sound hU.2) m hc f.val f.2
  rw [← h]; congr 1; funext a; exact hM a f

/-- the column checks of a packed weight matrix (once per matrix). -/
def chkW (n : ℕ) (PL QL : ℕ → ℕ) : ℕ → Bool
  | 0 => true
  | f + 1 => chkW n PL QL f && pbB KB n KC (PL f) && pbB KB n KC (QL f) && canB KB (PL f) (QL f) n

/-- the output checks of one Kronecker stage. -/
def chkO (n s U1 U2 U3 U4 : ℕ) (PL QL : ℕ → ℕ) (O1 O2 O3 O4 : ℕ) : ℕ → Bool
  | 0 => true
  | f + 1 => chkO n s U1 U2 U3 U4 PL QL O1 O2 O3 O4 f && kQ KB n s U1 U2 U3 U4 (PL f) (QL f) == ivP KB O1 O2 O3 O4 f

theorem chkVm_of (n s U1 U2 U3 U4 : ℕ) (PL QL : ℕ → ℕ) (O1 O2 O3 O4 : ℕ) : ∀ m, chkW n PL QL m = true →
    chkO n s U1 U2 U3 U4 PL QL O1 O2 O3 O4 m = true → chkVm KB n KC s U1 U2 U3 U4 PL QL O1 O2 O3 O4 m = true
  | 0, _, _ => rfl
  | m + 1, hw, ho => by
    simp only [chkW, chkO, Bool.and_eq_true] at hw ho
    simp only [chkVm, Bool.and_eq_true]
    exact ⟨⟨⟨⟨chkVm_of n s U1 U2 U3 U4 PL QL O1 O2 O3 O4 m hw.1.1.1 ho.1, hw.1.1.2⟩, hw.1.2⟩, hw.2⟩, ho.2⟩

/-- **Kronecker stage** with the column checks done once (`hW`). -/
theorem vmI_kron' {n m : ℕ} (hn : n ≤ 64) (M : Fin n → Fin m → ℚ) (s : ℕ) (PL QL : ℕ → ℕ)
    (hM : ∀ (a : Fin n) (f : Fin m), M a f = (wP KB n (PL f.val) (QL f.val) a.val : ℚ) / 2 ^ s) (hW : chkW n PL QL m = true)
    (U1 U2 U3 U4 O1 O2 O3 O4 : ℕ) (hU : pb4 n U1 U2 U3 U4 = true)
    (hc : chkO n s U1 U2 U3 U4 PL QL O1 O2 O3 O4 m = true) :
    ∀ f : Fin m, dotQ (fun e : Fin n => ivP KB U1 U2 U3 U4 e.val) (fun a => M a f) = ivP KB O1 O2 O3 O4 f.val :=
  vmI_kron hn M s PL QL hM U1 U2 U3 U4 O1 O2 O3 O4 hU (chkVm_of n s U1 U2 U3 U4 PL QL O1 O2 O3 O4 m hW hc)

end FiveAxioms.FC.Kr

namespace FiveAxioms.FC.Ev

open FiveAxioms.X FiveAxioms.FC.Tab FiveAxioms.FC

variable {P K T d r : ℕ} (θ : L3W K T d) (V : Fin d → Fin r → ℚ) (sqd : ℚ)

theorem at_l1 (t : Fin K) (k : Fin T) : (mkAtoms P θ V sqd).l1 t k = lnI P (e0I P θ t k) := by simp [mkAtoms]
theorem at_q1 (t : Fin K) (k : Fin T) :
    (mkAtoms P θ V sqd).q1 t k = vmI (ellI P θ.g θ.b ((mkAtoms P θ V sqd).l1 t k).n) θ.Wq := by simp [mkAtoms]
theorem at_k1 (t : Fin K) (k : Fin T) :
    (mkAtoms P θ V sqd).k1 t k = vmI (ellI P θ.g θ.b ((mkAtoms P θ V sqd).l1 t k).n) θ.Wk := by simp [mkAtoms]
theorem at_v1 (t : Fin K) (k : Fin T) :
    (mkAtoms P θ V sqd).v1 t k = vmI (vmI (ellI P θ.g θ.b ((mkAtoms P θ V sqd).l1 t k).n) θ.Wv) θ.Wo := by simp [mkAtoms]
theorem at_lR (a b : Fin K) (i : Fin T) :
    (mkAtoms P θ V sqd).lR a b i = lnI P (fun e => Iv.add (e0I P θ b i e) ((mkAtoms P θ V sqd).v1 a (prv i) e)) := by
  simp [mkAtoms]
theorem at_Q2 (a b : Fin K) (i : Fin T) : (mkAtoms P θ V sqd).Q2 a b i =
    fun f => mulQ (vmI (ellI P θ.g2 θ.b2 ((mkAtoms P θ V sqd).lR a b i).n) θ.Wq2 f) (1 / sqd) := by simp [mkAtoms]
theorem at_qpos (i : Fin T) : (mkAtoms P θ V sqd).qpos i =
    fun f => mulQ (sumI fun a => sumI fun b => (mkAtoms P θ V sqd).Q2 a b i f) (1 / ((K : ℚ) * K)) := by simp [mkAtoms]
theorem at_qtok (b : Fin K) : (mkAtoms P θ V sqd).qtok b =
    fun f => Iv.sub (mulQ (sumI fun a => sumI fun i => (mkAtoms P θ V sqd).Q2 a b i f) (1 / ((K : ℚ) * T)))
      (mulQ (sumI fun a => sumI fun b' => sumI fun i => (mkAtoms P θ V sqd).Q2 a b' i f) (1 / ((K : ℚ) * K * T))) := by
  simp [mkAtoms]
theorem at_qM (a b : Fin K) (i : Fin T) : (mkAtoms P θ V sqd).qM a b i =
    let A := mkAtoms P θ V sqd
    fun f => Iv.add (Iv.add (A.qtok b f) (A.qpos i f))
      (dotQ (fun k => dotQ (fun g => Iv.sub (Iv.sub (A.Q2 a b i g) (A.qtok b g)) (A.qpos i g)) (fun g => V g k))
        (fun k => V f k)) := by
  simp [mkAtoms]

/-- `fwd` reads only `q1`, `k1`, `v1`, `qM`. -/
theorem fwd_congr {A A' : Atoms K T d} (h1 : A.q1 = A'.q1) (h2 : A.k1 = A'.k1) (h3 : A.v1 = A'.v1) (h4 : A.qM = A'.qM)
    (c : Fin T → Fin K) : fwd P θ A sqd c = fwd P θ A' sqd c := by
  simp only [fwd, s1I, h1, h2, h3, h4]

theorem fwdOK_congr {A A' : Atoms K T d} (h1 : A.q1 = A'.q1) (h2 : A.k1 = A'.k1) (c : Fin T → Fin K) (F : Fwd T d) :
    fwdOK P A sqd c F = fwdOK P A' sqd c F := by
  cases A; cases A'; simp only at h1 h2; subst h1 h2; rfl

end FiveAxioms.FC.Ev
