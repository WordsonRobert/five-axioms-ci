import FiveAxioms.FC.RChk

/-! # FC6: psi1 and nv1 checker (atoms (x, j)), kernel side -/

namespace FiveAxioms.FC.Tab

/-- `‖Y/2^SS + t·x1/2^sN‖ ∈ [nl, nh]/2^Q` for every `t ∈ [2^Q/hi, 2^Q/lo]`, given `‖x1/2^sN‖ ≤ wb/2^Q`. -/
def chkTri (Q sN SS : ℕ) (lo hi : ℤ) (Y x1 : List ℤ) (nl nh wb : ℤ) : Bool :=
  let D2 : ℤ := 2 ^ (2 * (SS + sN))
  let Z := List.zipWith (fun u v => hi * 2 ^ sN * u + 2 ^ (Q + SS) * v) Y x1
  let Zn := dotL Z Z
  let d := (hi - lo) * wb
  decide (0 ≤ wb) && decide (dotL x1 x1 * 2 ^ (2 * Q) ≤ wb * wb * 2 ^ (2 * sN)) &&
  decide (0 ≤ nl) && decide ((nl * lo * hi + 2 ^ Q * d) ^ 2 * D2 ≤ Zn * lo ^ 2 * 2 ^ (2 * Q)) &&
  decide (0 ≤ nh * lo * hi - 2 ^ Q * d) && decide (Zn * lo ^ 2 * 2 ^ (2 * Q) ≤ (nh * lo * hi - 2 ^ Q * d) ^ 2 * D2)

/-- `Y0 = CC·2^d1 − C1·2^d2` (`cent v1 − c1` at the common scale, constant part). -/
def mkY0 (d1 d2 : ℕ) (CC C1 : List ℤ) : List ℤ := List.zipWith (fun a b => a * 2 ^ d1 - b * 2 ^ d2) CC C1

/-- One (x, j) atom: psi1 at both σ1 ends, then nv1. -/
def chkPCore (Q sx SU SBp sN SY SBv : ℕ) (RPs RV : ℤ) (UQ : List (List ℤ)) (lo hi : ℤ) (c Y0 x1 : List ℤ)
    (nl nh wb pv : ℤ) (pp : List ℤ) : Bool :=
  let Dp : ℤ := 2 ^ ((6 + sx) + SU)
  ((UQ.zip pp).all fun (col, p) =>
    decide (|p * 1 * Dp * lo - dotL c col * 2 ^ (Q + SBp)| ≤ RPs * 1 * Dp * lo) &&
    decide (|p * 1 * Dp * hi - dotL c col * 2 ^ (Q + SBp)| ≤ RPs * 1 * Dp * hi)) &&
  chkTri Q sN SY lo hi Y0 x1 nl nh wb &&
  decide ((pv - RV) * 2 ^ Q ≤ nl * 2 ^ SBv) && decide (nh * 2 ^ SBv ≤ (pv + RV) * 2 ^ Q)

def chkPAtoms (Q sx SU SBp sN SY SBv d1 d2 : ℕ) (RPs RV : ℤ) (UQ : List (List ℤ)) (CC C1 : List ℤ) (vec : ℕ → ℕ → List ℤ)
    (S : List (ℤ × ℤ)) (NX : List ℕ) (WBx : ℕ) (OFFx : ℤ) (WB : ℕ) (OFF : ℤ) (xs : List (ℕ × ℕ)) (P : List ℕ) : Bool :=
  xs.length == P.length && (xs.zip P).all fun (xj, p) =>
    let n := xj.1 * 63 + xj.2
    let r := unpk WB OFF 20 p
    let lo := (S.getD n (0, 0)).1
    let hi := (S.getD n (0, 0)).2
    chkSig sx Q (cent64 (vec xj.1 xj.2)) lo hi &&
    chkPCore Q sx SU SBp sN SY SBv RPs RV UQ lo hi (cent64 (vec xj.1 xj.2)) (mkY0 d1 d2 CC C1) (unpk WBx OFFx 64 (NX.getD n 0))
      (r.getD 0 0) (r.getD 1 0) (r.getD 2 0) (r.getD 3 0) (r.drop 4)

end FiveAxioms.FC.Tab
