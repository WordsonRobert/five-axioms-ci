import FiveAxioms.FC.KChain
import FiveAxioms.FC.EInst

/-! # FC7: per-context stages

Unfolding lemmas for the fields of `fwd` and `mkCtx`, extensionality of `Fwd`, `LNI`, `ECtx`, the layer-2 weight record
`KW2`, and the assembly lemma `Es_of`: once the atoms, the forward pass, the context data and the position value are
each proved equal to a literal, `Es` is `min (v / 2^P) (Bfb θ)`. -/

namespace FiveAxioms.FC.Ev

open FiveAxioms.X FiveAxioms.FC.Tab FiveAxioms.FC

variable {P K T d r : ℕ} (θ : L3W K T d) (A : Atoms K T d) (sqd : ℚ) (c : Fin T → Fin K)

theorem fw_a1 (i : Fin T) : (fwd P θ A sqd c).a1 i = csmI P (fun j => s1I P A sqd c i j) i := by simp [fwd]
theorem fw_h1 (j : Fin T) : (fwd P θ A sqd c).h1 j =
    fun e => Iv.add (e0I P θ (c j) j e) (dotI P (fun k => (fwd P θ A sqd c).a1 j k) (fun k => A.v1 (c k) k e)) := by
  simp [fwd]
theorem fw_l2 (j : Fin T) : (fwd P θ A sqd c).l2 j = lnI P ((fwd P θ A sqd c).h1 j) := by simp [fwd]
theorem fw_kx (j : Fin T) : (fwd P θ A sqd c).kx j = vmI (ellI P θ.g2 θ.b2 ((fwd P θ A sqd c).l2 j).n) θ.Wk2 := by
  simp [fwd]
theorem fw_V2 (j : Fin T) :
    (fwd P θ A sqd c).V2 j = vmI (vmI (ellI P θ.g2 θ.b2 ((fwd P θ A sqd c).l2 j).n) θ.Wv2) θ.Wo2 := by simp [fwd]
theorem fw_sm (i j : Fin T) : (fwd P θ A sqd c).sm i j = dotI P (A.qM (c (prv i)) (c i) i) ((fwd P θ A sqd c).kx j) := by
  simp [fwd]
theorem fw_am (i : Fin T) : (fwd P θ A sqd c).am i = csmI P ((fwd P θ A sqd c).sm i) i := by simp [fwd]
theorem fw_y (i : Fin T) : (fwd P θ A sqd c).y i =
    fun e => Iv.add ((fwd P θ A sqd c).h1 i e) (dotI P (fun j => (fwd P θ A sqd c).am i j) (fun j => (fwd P θ A sqd c).V2 j e)) := by
  simp [fwd]
theorem fw_ly (i : Fin T) : (fwd P θ A sqd c).ly i = lnI P ((fwd P θ A sqd c).y i) := by simp [fwd]

theorem LNI.ext' {d : ℕ} {L L' : LNI d} (h1 : L.c = L'.c) (h2 : L.sg = L'.sg) (h3 : L.n = L'.n) : L = L' := by
  cases L; cases L'; simp only at h1 h2 h3; subst h1 h2 h3; rfl

theorem Fwd.ext' {F F' : Fwd T d} (h1 : F.a1 = F'.a1) (h2 : F.h1 = F'.h1) (h3 : F.l2 = F'.l2) (h4 : F.kx = F'.kx)
    (h5 : F.V2 = F'.V2) (h6 : F.sm = F'.sm) (h7 : F.am = F'.am) (h8 : F.y = F'.y) (h9 : F.ly = F'.ly) : F = F' := by
  cases F; cases F'; simp only at *; subst_vars; rfl

section ctx
variable (D : EIn) (F : Fwd 63 64) (c : Fin 63 → Fin 8)

theorem mc_nal (j : Fin 63) (q : Fin 16) : (mkCtx P D F c).nal j q = nhI P F D.hal D.val c j q := by simp [mkCtx]
theorem mc_nbe (j : Fin 63) (q : Fin 16) : (mkCtx P D F c).nbe j q = nhI P F D.hbe D.vbe c j q := by simp [mkCtx]
theorem mc_phi (j : Fin 63) (q : Fin 16) : (mkCtx P D F c).phi j q = mulQ (nhI P F D.hpV D.vpV c j q) (D.sV q) := by
  simp [mkCtx]
theorem mc_nFq (j : Fin 63) (q : Fin 16) : (mkCtx P D F c).nFq j q = nhI P F D.hFq D.vFq c j q := by simp [mkCtx]
theorem mc_vh (j : Fin 63) (t : Fin 8) : (mkCtx P D F c).vh j t = (nhI P F D.hFr D.vFr c j t).add (ofQ P (D.cr t)) := by
  simp [mkCtx]
theorem mc_qyp (j : Fin 63) (q : Fin 16) : (mkCtx P D F c).qyp j q = h1projI P F D.hqy D.vqy c j q := by simp [mkCtx]
theorem mc_nnj (j : Fin 63) : (mkCtx P D F c).nnj j = nnI P (F.l2 j).sg := by simp [mkCtx]

theorem ECtx.ext' {C C' : ECtx} (h1 : C.nal = C'.nal) (h2 : C.nbe = C'.nbe) (h3 : C.phi = C'.phi) (h4 : C.nFq = C'.nFq)
    (h5 : C.vh = C'.vh) (h6 : C.qyp = C'.qyp) (h7 : C.nnj = C'.nnj) : C = C' := by
  cases C; cases C'; simp only at *; subst_vars; rfl

end ctx

/-- **assembly of `Es`** from the stage results. -/
theorem Es_of (θ : L3W 8 63 64) (V : Fin 64 → Fin 16 → ℚ) (sqd : ℚ) (D : EIn) (c : Fin 63 → Fin 8) (i : Fin 63)
    (hA : atomsOK (mkAtoms P θ V sqd) = true) (F : Fwd 63 64) (hF : fwd P θ (mkAtoms P θ V sqd) sqd c = F)
    (hOK : fwdOK P (mkAtoms P θ V sqd) sqd c F = true) (C : ECtx) (hC : mkCtx P D F c = C) (v : ℤ)
    (hE : Epos P θ D F C c i = some v) : Es P θ V sqd D c i = min ((v : ℚ) / 2 ^ P) (Bfb θ) := by
  unfold Es; rw [hF, hA, hOK, hC, hE]; rfl

end FiveAxioms.FC.Ev

namespace FiveAxioms.FC.Kr

open FiveAxioms.X FiveAxioms.FC

/-- the layer-2 weight record of a seed. -/
structure KW2 (θ : L3W 8 63 64) where
  k2 : KM θ.Wk2
  v2 : KM θ.Wv2
  o2 : KM θ.Wo2

end FiveAxioms.FC.Kr
