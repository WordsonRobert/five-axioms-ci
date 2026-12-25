import FiveAxioms.FC.TabChk

/-! # FC6: Gram (op-norm) certificate rows, kernel side.
`XT` holds the columns of `X` (n rows of length m), `L` the rows of the Cholesky factor (n × n). Row `i` of
`M = c² I − XᵀX − L Lᵀ` at scale 2^-S2 is `gramRow`; `chkGramRow` checks diagonal dominance (`Σ_j |M_ij| ≤ 2 M_ii`). -/

namespace FiveAxioms.FC.Tab

/-- `64 P = 64 I − J` (P the centring projection), row-major. -/
def P64 : List (List ℤ) := (List.range 64).map fun i => (List.range 64).map fun j => if i = j then 63 else -1

def gramRow (XT L : List (List ℤ)) (cI : ℤ) (e1 e2 e3 n i : ℕ) : List ℤ :=
  (List.range n).map fun j => (if i = j then cI * cI * 2 ^ e1 else 0) - dotL (XT.getD i []) (XT.getD j []) * 2 ^ e2 -
    dotL (L.getD i []) (L.getD j []) * 2 ^ e3

def chkGramRow (XT L : List (List ℤ)) (cI : ℤ) (e1 e2 e3 n i : ℕ) : Bool :=
  let r := gramRow XT L cI e1 e2 e3 n i
  decide (lsum (r.map fun x => |x|) ≤ 2 * r.getD i 0)

end FiveAxioms.FC.Tab
