import FiveAxioms.FC.KChain

/-! # FC7: the `qM` chain from a given `Q2` vector

The seed stage proves `okR w a b i` and `Q2K w a b i = Q` (a literal) for every `(a, b, i)`. `qM_eqL` then gives the
field `qM a b i` of `mkAtoms` from `Q` alone: only the digit checks of the two remaining Kronecker steps (`okV` of
`dQL`, `coL`) are left to evaluate, and `qML` reads `Q` instead of recomputing the `Q2` chain. -/

namespace FiveAxioms.FC.Kr

open Finset FiveAxioms.X FiveAxioms.FC.Tab FiveAxioms.FC.Ev FiveAxioms.FC

/-- the zero packed vector (default of literal lookups). -/
def z4 : Q4 := (0, 0, 0, 0)

variable {θ : L3W 8 63 64} {V : Fin 64 → Fin 16 → ℚ} (w : KW θ V)

/-- `dQK` with the `Q2` vector given. -/
def dQL (Q : Fin 64 → Iv) (qt : Fin 8 → Fin 64 → Iv) (qp : Fin 63 → Fin 64 → Iv) (b : Fin 8) (i : Fin 63) : Fin 64 → Iv :=
  fun g => Iv.sub (Iv.sub (Q g) (qt b g)) (qp i g)
/-- `coK` with the `Q2` vector given. -/
def coL (Q : Fin 64 → Iv) (qt : Fin 8 → Fin 64 → Iv) (qp : Fin 63 → Fin 64 → Iv) (b : Fin 8) (i : Fin 63) : Fin 16 → Iv :=
  w.Vc.mv (dQL Q qt qp b i)
/-- `qMK` with the `Q2` vector given. -/
def qML (Q : Fin 64 → Iv) (qt : Fin 8 → Fin 64 → Iv) (qp : Fin 63 → Fin 64 → Iv) (b : Fin 8) (i : Fin 63) : Fin 64 → Iv :=
  fun f => Iv.add (Iv.add (qt b f) (qp i f)) (w.Vr.mv (coL w Q qt qp b i) f)

/-- the digit checks left once `okR` holds. -/
def okL (Q : Fin 64 → Iv) (qt : Fin 8 → Fin 64 → Iv) (qp : Fin 63 → Fin 64 → Iv) (b : Fin 8) (i : Fin 63) : Bool :=
  okV (dQL Q qt qp b i) && okV (coL w Q qt qp b i)

theorem qM_eqL (qt : Fin 8 → Fin 64 → Iv) (qp : Fin 63 → Fin 64 → Iv) (ht : (mkAtoms 64 θ V 8).qtok = qt)
    (hp : (mkAtoms 64 θ V 8).qpos = qp) (a b : Fin 8) (i : Fin 63) (Q : Fin 64 → Iv) (hR : okR w a b i = true)
    (hQ : Q2K w a b i = Q) (h : okL w Q qt qp b i = true) :
    (mkAtoms 64 θ V 8).qM a b i = qML w Q qt qp b i := by
  subst hQ
  have hM : okM w qt qp a b i = true := by
    simp only [okM, hR, Bool.true_and]; exact h
  exact qM_eq w qt qp ht hp a b i hM

end FiveAxioms.FC.Kr
