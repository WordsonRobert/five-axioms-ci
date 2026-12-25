import FiveAxioms.FC.TabChk

/-! # FC6: V-table checker (LN1 sigma bracket + endpoint checks), kernel side -/

namespace FiveAxioms.FC.Tab

/-- `(lo/2^Q)² ≤ σ² ≤ (hi/2^Q)²` with `σ² = ∑c²/(64·4096·2^(2sx)) + 1/100000`, `c = 64·cent(v)·2^sx`. -/
def chkSig (sx Q : ℕ) (c : List ℤ) (lo hi : ℤ) : Bool :=
  let s2 := lsum (c.map (fun v => v * v))
  let D : ℤ := 64 * 4096 * 2 ^ (2 * sx)
  let num := s2 * 100000 + D
  decide (0 < lo) && decide (lo ≤ hi) && decide (lo * lo * D * 100000 ≤ num * 2 ^ (2 * Q)) && decide (num * 2 ^ (2 * Q) ≤ hi * hi * D * 100000)

/-- For every column `G`: `|p·KP·s − C·KC·s − N·KN| ≤ RADN·s` at `s = lo` and `s = hi`, `N = gc·G`, `C = b·G`. -/
def chkVRow (KP KC KN RADN : ℤ) (Gs : List (List ℤ)) (gc b : List ℤ) (lo hi : ℤ) (p : List ℤ) : Bool :=
  (Gs.zip p).all fun (G, pv) =>
    decide (|pv * KP * lo - dotL b G * KC * lo - dotL gc G * KN| ≤ RADN * lo) &&
    decide (|pv * KP * hi - dotL b G * KC * hi - dotL gc G * KN| ≤ RADN * hi)

def chkVAtoms (KP KC KN RADN : ℤ) (sx Q : ℕ) (Gs : List (List ℤ)) (g b : List ℤ) (vec : ℕ → ℕ → List ℤ) (WB : ℕ) (OFF : ℤ)
    (np : ℕ) (xs : List (ℕ × ℕ)) (S : List (ℤ × ℤ)) (P : List ℕ) : Bool :=
  xs.length == P.length && xs.length == S.length && ((xs.zip S).zip P).all fun (xs', p) =>
    let c := cent64 (vec xs'.1.1 xs'.1.2)
    chkSig sx Q c xs'.2.1 xs'.2.2 && chkVRow KP KC KN RADN Gs (hadL g c) b xs'.2.1 xs'.2.2 (unpk WB OFF np p)

end FiveAxioms.FC.Tab
