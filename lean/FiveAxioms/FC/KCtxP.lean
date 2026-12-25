import FiveAxioms.FC.KFwd
import FiveAxioms.FC.KDotP

/-! # FC7: context data through packed dot products

`h1projI` (and so `nhI`) is a 63-term `dotI` of the attention row `F.a1 j` against the gathered column
`k ↦ Vt (c k) k r` of a context-independent table. With the row stored packed (`iq`), the gathered column stored packed
and reversed (`ir`, checked once by `vOKr` and a bridge to the table), `h1proj_P` turns it into `dotP`. -/

namespace FiveAxioms.FC.Kr

open FiveAxioms.X FiveAxioms.FC FiveAxioms.FC.Ev

theorem h1proj_P (P : ℕ) {m : ℕ} (F : Fwd 63 64) (H Vt : Fin 8 → Fin 63 → Fin m → Iv) (c : Fin 63 → Fin 8) (j : Fin 63)
    (r : Fin m) (X Y : Q4) (My : ℕ) (hX : F.a1 j = fun k : Fin 63 => iq X k.val)
    (hY : ∀ k : Fin 63, Vt (c k) k r = ir 63 Y k.val) (hx : vOK 63 X 0 = true) (hy : vOKr 63 Y My = true) :
    h1projI P F H Vt c j r = (H (c j) j r).add (dotP P 63 X Y) := by
  have e1 : (fun k => F.a1 j k) = fun k : Fin 63 => iq X k.val := hX
  have e2 : (fun k => Vt (c k) k r) = fun k : Fin 63 => ir 63 Y k.val := funext hY
  simp only [h1projI]
  rw [e1, e2, dotP_eq0 P (by decide) X Y My hx hy]

end FiveAxioms.FC.Kr
