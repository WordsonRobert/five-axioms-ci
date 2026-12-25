"""A10 L2-B kernel cost pilot (L2B_DESIGN.md): Lean decide +kernel on the query-position-30 workload (base Gram slab + per-pair stage),
with real seed-0 data at the twin's scale. Writes the Lean file; timing is measured by building it. usage: x_l2b_pilot.py OUTDIR"""
import sys
import numpy as np
from x_l2_common import *

out = sys.argv[1]; C = load(0); w, T, K = C.w, C.T, C.K; S = 1 << 20; i0 = 30
h0 = w.E[:, None] + w.P[None, :T]; v1 = lnz(h0, *w.ln[0])[0] @ (w.Wv[0] @ w.Wo[0])
At = (w.ln[1][0][:, None] * (w.Wq[1] @ w.Wk[1].T) * w.ln[1][0][None]) / 8
Ai = np.rint(At * S).astype(np.int64)
q_rows = [np.rint(h0[t, i0] * S).astype(np.int64) for t in range(K)] + [np.rint(v1[t, i0 - 1] * S).astype(np.int64) for t in range(K)]
k_rows = [np.rint(h0[t, k] * S).astype(np.int64) for t in range(K) for k in range(i0 + 1)] + [np.rint(v1[t, k] * S).astype(np.int64) for t in range(K) for k in range(i0 + 1)]
L = lambda v: "[" + ", ".join(str(int(x)) for x in v) + "]"
lines = ["set_option maxRecDepth 100000", "namespace L2BPilot",
         "def dot : List Int → List Int → Int\n  | x :: xs, y :: ys => x * y + dot xs ys\n  | _, _ => 0",
         "def matv (A : List (List Int)) (x : List Int) : List Int := A.map (fun r => dot r x / 1048576)",
         "def At : List (List Int) := " + "[" + ", ".join(L(r) for r in Ai.T) + "]",
         "def krows : List (List Int) := [" + ", ".join(L(r) for r in k_rows) + "]"]
# (a) slab: for each query base row q: premultiply y = At^T q, then dot with every key row; check the sum equals the Python value
for n, q in enumerate(q_rows):
    y = (Ai.T @ q) // S; tot = int(sum(int(np.dot(y, kr)) for kr in k_rows))
    lines.append(f"def q{n} : List Int := {L(q)}")
    lines.append(f"theorem slab{n} : ((krows.map (fun kr => dot (matv At q{n}) kr)).foldl (· + ·) 0) = {tot} := by decide +kernel")
# (b) per-pair stage on the slab entries: one theorem per query atom (a, b) at i0; per key atom (t', a', j<=i0): ~12 multiplications
B = np.array([[int(np.dot((Ai.T @ q) // S, kr)) for kr in k_rows] for q in q_rows], dtype=object)      # [16, 496]
nk = K * (i0 + 1)                                                                                       # key rows per kind
rng = np.random.default_rng(0)
keys = [(ap, bp, j) for j in range(i0 + 1) for ap in range(K) for bp in range(K)]
sk = rng.integers(1 << 19, 1 << 21, (len(keys), 3)); lamk = rng.integers(0, 1 << 20, len(keys))
lines.append("def B : List (List Int) := [" + ", ".join(L(r) for r in B) + "]")
lines.append("def SK : List (List Int) := [" + ", ".join(L(r) for r in sk) + "]")
lines.append("def LK : List Int := " + L(lamk))
lines.append("def KH : List Nat := " + "[" + ", ".join(str(bp * (i0 + 1) + j) for ap, bp, j in keys) + "]")
lines.append("def KV : List Nat := " + "[" + ", ".join(str(nk + ap * (i0 + 1) + max(j - 1, 0)) for ap, bp, j in keys) + "]")
lines.append("""def pairv (bh bv : List Int) (sq : Int) (kh kv : Nat) (s : List Int) (l : Int) : Int :=
  match s with
  | [s0, s1, s2] =>
    let g := bh.getD kh 0 + bh.getD kv 0 + bv.getD kh 0 + bv.getD kv 0
    let a := g * sq / 1048576 * s0 / 1048576
    let b := (bh.getD kv 0 - bv.getD kh 0) * l / 1048576 * s1 / 1048576
    let c := (g * l / 1048576) * l / 1048576 * s2 / 1048576
    let d := (bv.getD kv 0 * sq / 1048576) * s1 / 1048576
    let e := (bh.getD kh 0 * s2 / 1048576) * l / 1048576
    a + max b c - min d e
  | _ => 0
def pairsOK (bh bv : List Int) (sq : Int) (bound : Int) : Bool :=
  let rec go : List Nat → List Nat → List (List Int) → List Int → Bool
    | kh :: khs, kv :: kvs, s :: ss, l :: ls => decide (pairv bh bv sq kh kv s l ≤ bound) && go khs kvs ss ls
    | _, _, _, _ => true
  go KH KV SK LK""")
def fdiv(a, b): return a // b
def pairv(bh, bv, sq, kh, kv, s, l):
    g = bh[kh] + bh[kv] + bv[kh] + bv[kv]; a = fdiv(fdiv(g * sq, S) * s[0], S)
    b = fdiv(fdiv((bh[kv] - bv[kh]) * l, S) * s[1], S); c = fdiv(fdiv(fdiv(g * l, S) * l, S) * s[2], S)
    d = fdiv(fdiv(bv[kv] * sq, S) * s[1], S); e = fdiv(fdiv(bh[kh] * s[2], S) * l, S)
    return a + max(b, c) - min(d, e)
KH = [bp * (i0 + 1) + j for ap, bp, j in keys]; KV = [nk + ap * (i0 + 1) + max(j - 1, 0) for ap, bp, j in keys]
n = 0
for a in range(K):
    for b in range(K):
        sq = int(rng.integers(1 << 19, 1 << 21)); bh, bv = list(B[b]), list(B[K + a])
        bound = max(pairv(bh, bv, sq, kh, kv, [int(x) for x in s_], int(l_)) for kh, kv, s_, l_ in zip(KH, KV, sk, lamk)) + 1
        lines.append(f"theorem pairs_{a}_{b} : pairsOK (B.getD {b} []) (B.getD {K + a} []) {sq} {bound} = true := by decide +kernel")
lines.append("end L2BPilot")
import re
lines = [re.sub(r"^def (At|krows|q[0-9]+|B|SK|LK|KH|KV|pairsOK|pairv) ", r"noncomputable def \1 ", l, flags=re.M) for l in lines]
# kernel-only data (noncomputable: no compiled code needed for decide +kernel); slab and pair stages timed as separate files
open(f"{out}/PilotSlab.lean", "w").write("\n".join(l for l in lines if not l.startswith("theorem pairs_")) + "\n")
open(f"{out}/PilotPairs.lean", "w").write("\n".join(l for l in lines if not l.startswith("theorem slab")) + "\n")
open(f"{out}/PilotData.lean", "w").write("\n".join(l for l in lines if not l.startswith("theorem")) + "\n")
print("pairs", len(keys) * 64, "slab mults", len(q_rows) * (64 * 64 + len(k_rows) * 64), "pair mults ~", len(keys) * 64 * 14)
