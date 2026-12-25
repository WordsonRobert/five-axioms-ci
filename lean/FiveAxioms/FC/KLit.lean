import FiveAxioms.FC.KVec

/-! # FC7: packed literal tables

Accessors for the literal tables of the FC7 stage certificates: an interval vector is four packed Nats
(`lo⁺, lo⁻, hi⁺, hi⁻`, digits base `2^200`, see `FC/KVec.lean`); tables are nested lists of such quadruples or of integers.
Missing entries read as `⟨0, 0⟩` / `0`. -/

namespace FiveAxioms.FC.Kr

open FiveAxioms.X

/-- the packing base of the stage literals. -/
abbrev KB : ℕ := 2 ^ 200

/-- a packed interval vector. -/
abbrev Q4 := ℕ × ℕ × ℕ × ℕ

/-- entry `k` of a packed interval vector. -/
def iq (q : Q4) (k : ℕ) : Iv := ivP KB q.1 q.2.1 q.2.2.1 q.2.2.2 k

def g1 (L : List Q4) (a k : ℕ) : Iv := iq (L.getD a (0, 0, 0, 0)) k
def g2 (L : List (List Q4)) (a b k : ℕ) : Iv := iq ((L.getD a []).getD b (0, 0, 0, 0)) k
def z1 (L : List ℤ) (a : ℕ) : ℤ := L.getD a 0
def z2 (L : List (List ℤ)) (a b : ℕ) : ℤ := (L.getD a []).getD b 0

end FiveAxioms.FC.Kr
