"""A8 Python twin: certified worst-case layer-1 leak table for an attn_only.Transformer (LN) checkpoint, computed with exactly the integer
algorithm the Lean kernel re-checks. Interval values are integers at scale 2^-P (outward rounding), as in lean X.Iv.

Semantics: u(t,k) = g * (x - mean x) / sqrt(var x + 1/100000) + b with x = E[t] + P[k]; q = u Wq, key = u Wk; score = q.key / 8 (d = 64).
For query (b = x_i, i) and previous token a = x_{i-1}: leak = 1 - attn(i, i-1) <= S/(1+S), with S >= sum_{k <= i, k != i-1} exp(U_k - L), where
L <= score(b,i; a,i-1), U_i >= score(b,i; b,i), and U_k >= max_t score(b,i; t,k) for k <= i-2. exp(-y) <= 1/T8(y) for y >= 0; any U_k > L gives lam = 1."""
from __future__ import annotations
from fractions import Fraction
from math import factorial
from typing import Any
import numpy as np

P = 24
LAMS = 30                          # lam and S are integers at scale 2^-LAMS


def ints(a: np.ndarray[Any, Any]) -> tuple[list[int], int]:
    """Exact dyadic ints at one common scale: values = m / 2^s."""
    fr = [Fraction(float(np.float32(x))) for x in a.ravel()]
    s = max(f.denominator.bit_length() - 1 for f in fr)
    return [int(f * (1 << s)) for f in fr], s


def fdiv(m: int, sh: int) -> int:
    return m >> sh if sh >= 0 else m << -sh          # floor(m / 2^sh)


def cdiv(m: int, sh: int) -> int:
    return -((-m) >> sh) if sh >= 0 else m << -sh


def iv(m: int, s: int) -> tuple[int, int]:
    """Interval at scale 2^-P enclosing m / 2^s."""
    return fdiv(m, s - P), cdiv(m, s - P)


def imul(I: tuple[int, int], J: tuple[int, int]) -> tuple[int, int]:
    c = [I[0] * J[0], I[0] * J[1], I[1] * J[0], I[1] * J[1]]
    return fdiv(min(c), P), cdiv(max(c), P)


def iadd(I: tuple[int, int], J: tuple[int, int]) -> tuple[int, int]:
    return I[0] + J[0], I[1] + J[1]


def idot(A: list[tuple[int, int]], B: list[tuple[int, int]]) -> tuple[int, int]:
    acc = (0, 0)
    for x, y in zip(A, B):
        acc = iadd(imul(x, y), acc)        # same association as lean Iv.dot: mul(head) + dot(tail)
    return acc


def idot_lean(A: list[tuple[int, int]], B: list[tuple[int, int]]) -> tuple[int, int]:
    if not A:
        return (0, 0)
    return iadd(imul(A[0], B[0]), idot_lean(A[1:], B[1:]))


def isqrt_floor_inv(num: int, den: int) -> int:
    """rlo = floor(2^P / sqrt(num/den)) via integer search: largest r with r^2 * num <= 2^(2P) * den."""
    lo, hi = 0, 1 << 60
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid * mid * num <= (1 << (2 * P)) * den:
            lo = mid
        else:
            hi = mid - 1
    return lo


def term_int(Y: int) -> int:
    """ceil(2^LAMS / T8(y)) with y = Y / 2^(P+3) >= 0 (so the term bounds exp(-y))."""
    sh = P + 3
    num = factorial(8) << (8 * sh)
    den = sum((factorial(8) // factorial(n)) * Y ** n << (sh * (8 - n)) for n in range(9))
    return -((-(num << LAMS)) // den)


def certify(W: dict[str, np.ndarray[Any, Any]], T: int) -> dict[str, Any]:
    """All hint data of lean X.L1Data, computed exactly as the lean checker recomputes it."""
    E, Pm, g, b, Wq, Wk = W["E"], W["P"][:T], W["g"], W["b"], W["Wq"], W["Wk"]
    K, d = E.shape; assert d == 64
    Ei, sE = ints(E); Pi, sP = ints(Pm); gi, sg = ints(g); bi, sb = ints(b); qi, sq = ints(Wq); ki, sk = ints(Wk)
    sx = max(sE, sP)
    eI = [[Ei[t * d + e] << (sx - sE) for e in range(d)] for t in range(K)]
    pI = [[Pi[k * d + e] << (sx - sP) for e in range(d)] for k in range(T)]
    qI = [[qi[a * d + f] for f in range(d)] for a in range(d)]; kI = [[ki[a * d + f] for f in range(d)] for a in range(d)]
    G = [iv(gi[e], sg) for e in range(d)]; B = [iv(bi[e], sb) for e in range(d)]
    qC = [[iv(qI[a][f], sq) for a in range(d)] for f in range(d)]; kC = [[iv(kI[a][f], sk) for a in range(d)] for f in range(d)]
    xs, rlo, ul, ql, kl = {}, {}, {}, {}, {}
    for t in range(K):
        for k in range(T):
            X = [eI[t][e] + pI[k][e] for e in range(d)]
            Sx = sum(X); Y = [d * x - Sx for x in X]
            num = 100000 * sum(y * y for y in Y) + d ** 3 * (1 << (2 * sx)); den = 100000 * d ** 3 * (1 << (2 * sx))
            r = isqrt_floor_inv(num, den)
            assert r >= 0 and r * r * num <= (1 << (2 * P)) * den <= (r + 1) * (r + 1) * num
            u = [iadd(imul(imul(G[e], iv(Y[e], sx + 6)), (r, r + 1)), B[e]) for e in range(d)]
            xs[t, k], rlo[t, k], ul[t, k] = Sx, r, u
            ql[t, k] = [idot(u, qC[f]) for f in range(d)]; kl[t, k] = [idot(u, kC[f]) for f in range(d)]
    Uh = np.zeros((K, T, T), dtype=object); Lh = np.zeros((K, K, T), dtype=object); lam = np.zeros((K, K, T), dtype=object)
    for i in range(T):
        for bq in range(K):
            q = ql[bq, i]
            others = [k for k in range(T) if k + 1 < i or k == i]
            for k in others:
                Uh[bq, i, k] = idot(q, kl[bq, i])[1] if k == i else max(idot(q, kl[t, k])[1] for t in range(K))
            if i == 0:
                continue
            for a in range(K):
                L = idot(q, kl[a, i - 1])[0]; Lh[a, bq, i] = L
                if any(Uh[bq, i, k] > L for k in others):
                    lam[a, bq, i] = 1 << LAMS; continue
                S = sum(term_int(L - Uh[bq, i, k]) for k in others)
                lam[a, bq, i] = -((-(S << LAMS)) // ((1 << LAMS) + S))
                assert (S << LAMS) <= lam[a, bq, i] * ((1 << LAMS) + S)
    return dict(K=K, T=T, d=d, sx=sx, sg=sg, sb=sb, sq=sq, sk=sk, eI=eI, pI=pI, gI=gi, bI=bi, qI=qI, kI=kI, xs=xs, rlo=rlo,
                qC=qC, kC=kC, ul=ul, ql=ql, kl=kl, Uh=Uh, Lh=Lh, lam=lam)


def lean_data(C: dict[str, Any], name: str) -> str:
    K, T, d = C["K"], C["T"], C["d"]
    def L(xs: list[str]) -> str:
        return "[" + ", ".join(xs) + "]"

    def I(v: tuple[int, int]) -> str:
        return f"X.Iv.mk ({v[0]}) ({v[1]})"

    def z(n: object) -> str:
        return f"({n})"

    out = ["import FiveAxioms.ExplainDefs", "", "/-! A8 certificate data (generated by fiveax/explain/cert_l1.py; do not edit). -/", "",
           "namespace FiveAxioms.A8", "open FiveAxioms", ""]
    def dfn(n: str, ty: str, body: str) -> None:
        out.append(f"noncomputable def {name}_{n} : {ty} :=\n  {body}\n")
    dfn("eI", "List (List ℤ)", L([L([z(x) for x in r]) for r in C["eI"]]))
    dfn("pI", "List (List ℤ)", L([L([z(x) for x in r]) for r in C["pI"]]))
    dfn("gI", "List ℤ", L([z(x) for x in C["gI"]])); dfn("bI", "List ℤ", L([z(x) for x in C["bI"]]))
    dfn("qI", "List (List ℤ)", L([L([z(x) for x in r]) for r in C["qI"]])); dfn("kI", "List (List ℤ)", L([L([z(x) for x in r]) for r in C["kI"]]))
    dfn("xs", "List (List ℤ)", L([L([z(C["xs"][t, k]) for k in range(T)]) for t in range(K)]))
    dfn("rlo", "List (List ℤ)", L([L([z(C["rlo"][t, k]) for k in range(T)]) for t in range(K)]))
    dfn("qC", "List (List X.Iv)", L([L([I(v) for v in col]) for col in C["qC"]]))
    dfn("kC", "List (List X.Iv)", L([L([I(v) for v in col]) for col in C["kC"]]))
    for n in ("ul", "ql", "kl"):
        dfn(n, "List (List (List X.Iv))", L([L([L([I(v) for v in C[n][t, k]]) for k in range(T)]) for t in range(K)]))
    dfn("Uh", "List (List (List ℤ))", L([L([L([z(C["Uh"][b, i, k]) for k in range(T)]) for i in range(T)]) for b in range(K)]))
    for n in ("Lh", "lam"):
        dfn(n, "List (List (List ℤ))", L([L([L([z(C[n][a, b, i]) for i in range(T)]) for b in range(K)]) for a in range(K)]))
    def g2(n: str, dflt: str) -> str:
        return f"(({name}_{n}.getD t.val []).getD k.val {dflt})"
    out.append(f"""noncomputable def {name} : X.L1Data {K} {T} {d} where
  sd := 8
  prec := {P}
  sx := {C["sx"]}
  sg := {C["sg"]}
  sb := {C["sb"]}
  sq := {C["sq"]}
  sk := {C["sk"]}
  eI t f := ({name}_eI.getD t.val []).getD f.val 0
  pI k f := ({name}_pI.getD k.val []).getD f.val 0
  gI e := {name}_gI.getD e.val 0
  bI e := {name}_bI.getD e.val 0
  qI a f := ({name}_qI.getD a.val []).getD f.val 0
  kI a f := ({name}_kI.getD a.val []).getD f.val 0
  xs t k := {g2("xs", "0")}
  rlo t k := {g2("rlo", "0")}
  qC f := {name}_qC.getD f.val []
  kC f := {name}_kC.getD f.val []
  ul t k := {g2("ul", "[]")}
  ql t k := {g2("ql", "[]")}
  kl t k := {g2("kl", "[]")}
  Uh b i k := (({name}_Uh.getD b.val []).getD i.val []).getD k.val 0
  Lh a b i := (({name}_Lh.getD a.val []).getD b.val []).getD i.val 0
  lam a b i := (({name}_lam.getD a.val []).getD b.val []).getD i.val 0

end FiveAxioms.A8
""")
    return "\n".join(out)


def weights_of(m: Any, T: int) -> dict[str, np.ndarray[Any, Any]]:
    b0 = m.blocks[0]; d = m.tok.weight.shape[1]; W = b0.qkv.weight.detach().float().numpy()
    return dict(E=m.tok.weight.detach().float().numpy(), P=m.pos.weight.detach().float().numpy(), g=b0.ln1.weight.detach().float().numpy(),
                b=b0.ln1.bias.detach().float().numpy(), Wq=W[:d].T.copy(), Wk=W[d:2 * d].T.copy())
