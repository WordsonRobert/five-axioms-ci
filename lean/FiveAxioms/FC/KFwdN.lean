import FiveAxioms.FC.KFwd

/-! FC7: the fallback branch of `Es`. If the stage results show `Epos = none` (a `posOK` flag fails, e.g. a non-positive
certified LN_f scale bound `Q.sxl`), then `Es` is the trivial bound `Bfb θ`. This is the `none` arm of the definition of `Es`
(FC/EInst.lean); `Es_of` (FC/KFwd.lean) is the `some` arm. -/

namespace FiveAxioms.FC.Ev

open FiveAxioms.X FiveAxioms.FC

variable {P : ℕ}

/-- **assembly of `Es`** in the fallback case. -/
theorem Es_of_none (θ : L3W 8 63 64) (V : Fin 64 → Fin 16 → ℚ) (sqd : ℚ) (D : EIn) (c : Fin 63 → Fin 8) (i : Fin 63)
    (hA : atomsOK (mkAtoms P θ V sqd) = true) (F : Fwd 63 64) (hF : fwd P θ (mkAtoms P θ V sqd) sqd c = F)
    (hOK : fwdOK P (mkAtoms P θ V sqd) sqd c F = true) (C : ECtx) (hC : mkCtx P D F c = C)
    (hE : Epos P θ D F C c i = none) : Es P θ V sqd D c i = Bfb θ := by
  unfold Es; rw [hF, hA, hOK, hC, hE]; rfl

/-- the maximum over the 8 output tokens depends only on the function: lets the generator prove `GtIm … t = g_t` one token
at a time (8 small kernel decisions instead of one large one). -/
theorem max'_image_congr {f g : Fin 8 → ℤ} (h : f = g) :
    (Finset.univ.image f).max' (Finset.univ_nonempty.image f) = (Finset.univ.image g).max' (Finset.univ_nonempty.image g) := by
  subst h; rfl

end FiveAxioms.FC.Ev
