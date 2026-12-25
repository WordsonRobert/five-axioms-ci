"""Python transliteration of the Lean evaluator `FiveAxioms.FC.Ev.Es` (lean/FiveAxioms/FC/EInst.lean) and of every computable
definition it depends on (FC/Iv.lean, ExplainDefs.lean (Iv, fdivP, cdivP, Iv.mul, taylor, expErr), FC/EIv.lean, FC/EFwd.lean,
FC/EInst.lean, FC/TabChk.lean (unpk, cent64, hadL, ucol, lsum)), plus loaders for the seed-0 inputs `W.θ0`, `W.V0` (FC/W0.lean,
A8/Data.lean) and `T0.D0` (FC/T0/EDef.lean and its data modules).

Conventions (matching Lean 4 / Mathlib):
  * ℚ is `fractions.Fraction`; ℤ and ℕ are Python ints.
  * `Int./` is Euclidean division (`Int.ediv`, total: `x / 0 = 0`), implemented by `ediv`.
  * `⌊q⌋`, `⌈q⌉` on ℚ are floor/ceiling (`floorq`, `ceilq`).
  * `Nat.sqrt` is `math.isqrt`; `Int.toNat` clamps at 0; `Nat.log 2 n` is `n.bit_length() - 1` for `n ≥ 1`, else 0.
  * `memo1/memo2/memo3` are the identity (lemmas `memo1_id` etc.).
  * `Fin n → α` is a Python list of length n; `Finset.univ.filter (· ≤ i)` is `range(i + 1)`.
Exact rational sums are computed with integer numerators over a common denominator; the result (floor/ceil of the exact rational)
is the same value the Lean definition denotes.

Not cross-validated against Lean kernel evaluation."""
from __future__ import annotations

import re
import sys
from dataclasses import dataclass
from fractions import Fraction
from math import factorial, gcd, isqrt
from pathlib import Path
from typing import Callable, Sequence

Iv = tuple[int, int]
IvVec = list[Iv]

ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / "lean" / "FiveAxioms"


# ================================================================ Lean integer / rational primitives
def ediv(a: int, b: int) -> int:
    """Lean 4 `Int./` (`Int.ediv`): Euclidean division, `a / 0 = 0`."""
    if b > 0:
        return a // b
    if b == 0:
        return 0
    return -(a // (-b))


def floorq(q: Fraction) -> int:
    return q.numerator // q.denominator


def ceilq(q: Fraction) -> int:
    return -((-q.numerator) // q.denominator)


def to_nat(z: int) -> int:
    return z if z > 0 else 0


def nat_log2(n: int) -> int:
    return n.bit_length() - 1 if n >= 1 else 0


def pow2(n: int) -> int:
    return 1 << n


# ================================================================ ExplainDefs.lean: Iv, fdivP, cdivP, Iv.mul, taylor, expErr
def iv_add(I: Iv, J: Iv) -> Iv:
    return (I[0] + J[0], I[1] + J[1])


def iv_neg(I: Iv) -> Iv:
    return (-I[1], -I[0])


def fdivP(P: int, m: int) -> int:
    return ediv(m, pow2(P))


def cdivP(P: int, m: int) -> int:
    return -ediv(-m, pow2(P))


def iv_mul(P: int, I: Iv, J: Iv) -> Iv:
    a = I[0] * J[0]
    b = I[0] * J[1]
    c = I[1] * J[0]
    d = I[1] * J[1]
    return (fdivP(P, min(min(a, b), min(c, d))), cdivP(P, max(max(a, b), max(c, d))))


def taylor(r: Fraction, n: int) -> Fraction:
    """`taylor r n = ∑_{m<n} r^m / m!` (exact; computed over the common denominator den(r)^(n-1)·(n-1)!)."""
    if n == 0:
        return Fraction(0)
    p, q = r.numerator, r.denominator
    nm1 = n - 1
    fn = factorial(nm1)
    num = 0
    pm = 1                      # p^m
    for m in range(n):
        num += pm * q ** (nm1 - m) * (fn // factorial(m))
        pm *= p
    return Fraction(num, q ** nm1 * fn)


def expErr(r: Fraction, n: int) -> Fraction:
    return abs(r) ** n * (Fraction(n + 1) / (Fraction(factorial(n)) * n))


# ================================================================ FC/Iv.lean
def iv_sub(I: Iv, J: Iv) -> Iv:
    return iv_add(I, iv_neg(J))


def iv_recip(P: int, I: Iv) -> Iv:
    t = pow2(2 * P)
    return (ediv(t, I[1]), -ediv(-t, I[0]))


def iv_sqrt(P: int, I: Iv) -> Iv:
    return (isqrt(to_nat(I[0]) * pow2(P)), isqrt(to_nat(I[1]) * pow2(P)) + 1)


# ================================================================ FC/EIv.lean
def ofQ(P: int, q: Fraction) -> Iv:
    s = q * pow2(P)
    return (floorq(s), ceilq(s))


def mulQ(I: Iv, w: Fraction) -> Iv:
    """`⟨⌊tlo I w⌋, ⌈thi I w⌉⟩`."""
    n, d = w.numerator, w.denominator
    if w >= 0:
        return ((I[0] * n) // d, -((-(I[1] * n)) // d))
    return ((I[1] * n) // d, -((-(I[0] * n)) // d))


@dataclass(frozen=True)
class QVec:
    """A rational vector `w k = nums[k] / den` (den > 0): the point weights of `dotQ`."""
    nums: tuple[int, ...]
    den: int


def qvec(ws: Sequence[Fraction]) -> QVec:
    den = 1
    for w in ws:
        den = den * w.denominator // gcd(den, w.denominator)
    return QVec(tuple(w.numerator * (den // w.denominator) for w in ws), den)


def dotQ(x: Sequence[Iv], w: QVec) -> Iv:
    """`⟨⌊∑ k, tlo (x k) (w k)⌋, ⌈∑ k, thi (x k) (w k)⌉⟩`."""
    lo = 0
    hi = 0
    for (a, b), n in zip(x, w.nums, strict=True):
        if n >= 0:
            lo += a * n
            hi += b * n
        else:
            lo += b * n
            hi += a * n
    return (lo // w.den, -((-hi) // w.den))


def clo(I: Iv, J: Iv) -> int:
    return min(min(I[0] * J[0], I[0] * J[1]), min(I[1] * J[0], I[1] * J[1]))


def chi(I: Iv, J: Iv) -> int:
    return max(max(I[0] * J[0], I[0] * J[1]), max(I[1] * J[0], I[1] * J[1]))


def dotI(P: int, x: Sequence[Iv], y: Sequence[Iv]) -> Iv:
    lo = 0
    hi = 0
    for I, J in zip(x, y, strict=True):
        a = I[0] * J[0]
        b = I[0] * J[1]
        c = I[1] * J[0]
        d = I[1] * J[1]
        lo += min(min(a, b), min(c, d))
        hi += max(max(a, b), max(c, d))
    return (fdivP(P, lo), cdivP(P, hi))


def sumI(x: Sequence[Iv]) -> Iv:
    return (sum(I[0] for I in x), sum(I[1] for I in x))


def divI(P: int, I: Iv, J: Iv) -> Iv:
    return iv_mul(P, I, iv_recip(P, J))


def sqI(P: int, I: Iv) -> Iv:
    if 0 <= I[0]:
        return (fdivP(P, I[0] * I[0]), cdivP(P, I[1] * I[1]))
    if I[1] <= 0:
        return (fdivP(P, I[1] * I[1]), cdivP(P, I[0] * I[0]))
    return (0, cdivP(P, max(I[0] * I[0], I[1] * I[1])))


def absI(I: Iv) -> Iv:
    if 0 <= I[0]:
        return I
    if I[1] <= 0:
        return iv_neg(I)
    return (0, max(-I[0], I[1]))


def minI(I: Iv, J: Iv) -> Iv:
    return (min(I[0], J[0]), min(I[1], J[1]))


def maxI(I: Iv, J: Iv) -> Iv:
    return (max(I[0], J[0]), max(I[1], J[1]))


def posI(I: Iv) -> Iv:
    return (max(I[0], 0), max(I[1], 0))


def sqF(P: int, k: int, a: int) -> int:
    for _ in range(k):
        a = fdivP(P, a * a)
    return a


def sqC(P: int, k: int, a: int) -> int:
    for _ in range(k):
        a = cdivP(P, a * a)
    return a


def expK(P: int, x: int) -> int:
    return nat_log2(abs(x) // pow2(P)) + 2


EXPN = 22


def expLoI(P: int, x: int) -> int:
    k = expK(P, x)
    r = Fraction(x, pow2(P + k))
    lo = floorq((taylor(r, EXPN) - expErr(r, EXPN)) * pow2(P))
    return 0 if lo <= 0 else sqF(P, k, lo)


def expHiI(P: int, x: int) -> int:
    k = expK(P, x)
    r = Fraction(x, pow2(P + k))
    return sqC(P, k, ceilq((taylor(r, EXPN) + expErr(r, EXPN)) * pow2(P)))


def expI(P: int, I: Iv) -> Iv:
    return (expLoI(P, I[0]), expHiI(P, I[1]))


# ================================================================ FC/EFwd.lean (layer-norm, matrices, softmax)
@dataclass
class LNI:
    c: IvVec
    sg: Iv
    n: IvVec


def epsI(P: int) -> Iv:
    return ofQ(P, Fraction(1, 100000))


def sqrtI(P: int, I: Iv) -> Iv:
    return iv_sqrt(P, posI(I))


def lnI(P: int, h: Sequence[Iv]) -> LNI:
    d = len(h)
    mu = mulQ(sumI(h), Fraction(1) / Fraction(d))
    c = [iv_sub(h[e], mu) for e in range(d)]
    var = mulQ(sumI([sqI(P, c[e]) for e in range(d)]), Fraction(1) / Fraction(d))
    sg = sqrtI(P, iv_add(var, epsI(P)))
    return LNI(c, sg, [divI(P, c[e], sg) for e in range(d)])


QMat = list[QVec]          # column f of a rational matrix M (M a f over a), as point weights


def qmat(M: Sequence[Sequence[Fraction]]) -> QMat:
    d = len(M[0])
    return [qvec([M[a][f] for a in range(len(M))]) for f in range(d)]


def vmI(x: Sequence[Iv], Mc: QMat) -> IvVec:
    return [dotQ(x, col) for col in Mc]


def ellI(P: int, g: Sequence[Fraction], b: Sequence[Fraction], n: Sequence[Iv]) -> IvVec:
    return [iv_add(mulQ(n[e], g[e]), ofQ(P, b[e])) for e in range(len(n))]


def rowMax(s: Sequence[Iv], i: int) -> int:
    return max(s[j][1] for j in range(i + 1))


def csmE(P: int, s: Sequence[Iv], i: int) -> IvVec:
    m = rowMax(s, i)
    return [expI(P, (s[j][0] - m, s[j][1] - m)) if j <= i else (0, 0) for j in range(len(s))]


def csmTot_of(e: Sequence[Iv]) -> Iv:
    return sumI(e)


def csmTot(P: int, s: Sequence[Iv], i: int) -> Iv:
    return sumI(csmE(P, s, i))


def csmI_of(P: int, e: Sequence[Iv], i: int) -> IvVec:
    """`csmI P s i` given `e = csmE P s i` (`csmI` memoises `csmE` and recomputes `csmTot` from the same values)."""
    t = sumI(e)
    return [divI(P, e[j], t) if j <= i else (0, 0) for j in range(len(e))]


def csmI(P: int, s: Sequence[Iv], i: int) -> IvVec:
    return csmI_of(P, csmE(P, s, i), i)


# ================================================================ weights
@dataclass
class L3W:
    """`L3W K T d` (FCDefs / L2BDefs / ExplainDefs field names)."""
    K: int
    T: int
    d: int
    E: list[list[Fraction]]      # Fin K → Fin d
    P: list[list[Fraction]]      # Fin T → Fin d
    g: list[Fraction]
    b: list[Fraction]
    Wq: list[list[Fraction]]
    Wk: list[list[Fraction]]
    Wv: list[list[Fraction]]
    Wo: list[list[Fraction]]
    g2: list[Fraction]
    b2: list[Fraction]
    Wq2: list[list[Fraction]]
    Wk2: list[list[Fraction]]
    Wv2: list[list[Fraction]]
    Wo2: list[list[Fraction]]
    gf: list[Fraction]
    bf: list[Fraction]
    U: list[list[Fraction]]      # Fin d → Fin K


def prv(j: int) -> int:
    return j - 1 if j >= 1 else 0


# ================================================================ FC/EFwd.lean: atoms
@dataclass
class Atoms:
    l1: list[list[LNI]]
    q1: list[list[IvVec]]
    k1: list[list[IvVec]]
    v1: list[list[IvVec]]
    lR: list[list[list[LNI]]]
    Q2: list[list[list[IvVec]]]
    qpos: list[IvVec]
    qtok: list[IvVec]
    qM: list[list[list[IvVec]]]


def e0I(P: int, th: L3W, t: int, k: int) -> IvVec:
    return [ofQ(P, th.E[t][e] + th.P[k][e]) for e in range(th.d)]


def mkAtoms(P: int, th: L3W, V: Sequence[Sequence[Fraction]], sqd: Fraction,
            log: Callable[[str], None] | None = None) -> Atoms:
    K, T, d = th.K, th.T, th.d
    r = len(V[0])
    Wv, Wo, Wq, Wk, Wq2 = qmat(th.Wv), qmat(th.Wo), qmat(th.Wq), qmat(th.Wk), qmat(th.Wq2)
    l1 = [[lnI(P, e0I(P, th, t, k)) for k in range(T)] for t in range(K)]
    u = [[ellI(P, th.g, th.b, l1[t][k].n) for k in range(T)] for t in range(K)]
    v1 = [[vmI(vmI(u[t][k], Wv), Wo) for k in range(T)] for t in range(K)]
    if log:
        log("atoms: layer-1 done")
    e0 = [[e0I(P, th, b, i) for i in range(T)] for b in range(K)]
    lR = [[[lnI(P, [iv_add(e0[b][i][e], v1[a][prv(i)][e]) for e in range(d)]) for i in range(T)] for b in range(K)]
          for a in range(K)]
    isqd = Fraction(1) / sqd
    Q2: list[list[list[IvVec]]] = []
    for a in range(K):
        Q2a: list[list[IvVec]] = []
        for b in range(K):
            Q2ab: list[IvVec] = []
            for i in range(T):
                el = ellI(P, th.g2, th.b2, lR[a][b][i].n)
                Q2ab.append([mulQ(x, isqd) for x in vmI(el, Wq2)])
            Q2a.append(Q2ab)
        Q2.append(Q2a)
    if log:
        log("atoms: Q2 done")
    kk = Fraction(1) / (Fraction(K) * K)
    qpos = [[mulQ(sumI([sumI([Q2[a][b][i][f] for b in range(K)]) for a in range(K)]), kk) for f in range(d)]
            for i in range(T)]
    kt = Fraction(1) / (Fraction(K) * T)
    kkt = Fraction(1) / (Fraction(K) * K * T)
    tot = [sumI([sumI([sumI([Q2[a][b2][i][f] for i in range(T)]) for b2 in range(K)]) for a in range(K)]) for f in range(d)]
    qtok = [[iv_sub(mulQ(sumI([sumI([Q2[a][b][i][f] for i in range(T)]) for a in range(K)]), kt), mulQ(tot[f], kkt))
             for f in range(d)] for b in range(K)]
    Vc = [qvec([V[g][k] for g in range(d)]) for k in range(r)]        # fun g => V g k
    Vr = [qvec([V[f][k] for k in range(r)]) for f in range(d)]        # fun k => V f k
    qM: list[list[list[IvVec]]] = []
    for a in range(K):
        qMa: list[list[IvVec]] = []
        for b in range(K):
            qMab: list[IvVec] = []
            for i in range(T):
                dlt = [iv_sub(iv_sub(Q2[a][b][i][g], qtok[b][g]), qpos[i][g]) for g in range(d)]
                co = [dotQ(dlt, Vc[k]) for k in range(r)]
                qMab.append([iv_add(iv_add(qtok[b][f], qpos[i][f]), dotQ(co, Vr[f])) for f in range(d)])
            qMa.append(qMab)
        qM.append(qMa)
    if log:
        log("atoms: qM done")
    q1 = [[vmI(u[t][k], Wq) for k in range(T)] for t in range(K)]
    k1 = [[vmI(u[t][k], Wk) for k in range(T)] for t in range(K)]
    return Atoms(l1, q1, k1, v1, lR, Q2, qpos, qtok, qM)


def atomsOK(A: Atoms) -> bool:
    return all(0 < x.sg[0] for row in A.l1 for x in row) and all(0 < x.sg[0] for r1 in A.lR for r2 in r1 for x in r2)


# ================================================================ FC/EFwd.lean: per-context forward pass
@dataclass
class Fwd:
    a1: list[IvVec]
    h1: list[IvVec]
    l2: list[LNI]
    kx: list[IvVec]
    V2: list[IvVec]
    sm: list[IvVec]
    am: list[IvVec]
    y: list[IvVec]
    ly: list[LNI]
    # the softmax totals `csmTot` of the two attention layers (by-products used by `fwdOK`)
    tot1: list[Iv]
    totm: list[Iv]


def rTq(th: L3W, t: int, e: int) -> Fraction:
    return th.gf[e] * (th.U[e][t] - sum(th.U[e], Fraction(0)) / th.K)


def s1I(P: int, A: Atoms, sqd: Fraction, c: Sequence[int], i: int, j: int) -> Iv:
    return mulQ(dotI(P, A.q1[c[i]][i], A.k1[c[j]][j]), Fraction(1) / sqd)


def fwd(P: int, th: L3W, A: Atoms, sqd: Fraction, c: Sequence[int]) -> Fwd:
    T, d = th.T, th.d
    Wk2, Wv2, Wo2 = qmat(th.Wk2), qmat(th.Wv2), qmat(th.Wo2)
    a1: list[IvVec] = []
    tot1: list[Iv] = []
    for i in range(T):
        # s1I for j > i is never read (csmE masks it to ⟨0,0⟩ and rowMax ranges over j ≤ i); filled with ⟨0,0⟩.
        s = [s1I(P, A, sqd, c, i, j) if j <= i else (0, 0) for j in range(T)]
        e = csmE(P, s, i)
        tot1.append(sumI(e))
        a1.append(csmI_of(P, e, i))
    h1 = [[iv_add(e0I(P, th, c[j], j)[e], dotI(P, a1[j], [A.v1[c[k]][k][e] for k in range(T)])) for e in range(d)]
          for j in range(T)]
    l2 = [lnI(P, h1[j]) for j in range(T)]
    u2 = [ellI(P, th.g2, th.b2, l2[j].n) for j in range(T)]
    kx = [vmI(u2[j], Wk2) for j in range(T)]
    V2 = [vmI(vmI(u2[j], Wv2), Wo2) for j in range(T)]
    sm = [[dotI(P, A.qM[c[prv(i)]][c[i]][i], kx[j]) for j in range(T)] for i in range(T)]
    am: list[IvVec] = []
    totm: list[Iv] = []
    for i in range(T):
        e = csmE(P, sm[i], i)
        totm.append(sumI(e))
        am.append(csmI_of(P, e, i))
    y = [[iv_add(h1[i][e], dotI(P, am[i], [V2[j][e] for j in range(T)])) for e in range(d)] for i in range(T)]
    ly = [lnI(P, y[i]) for i in range(T)]
    return Fwd(a1, h1, l2, kx, V2, sm, am, y, ly, tot1, totm)


def mI(rq: Sequence[QVec], F: Fwd, i: int, t: int) -> Iv:
    """`mI θ F i t = dotQ (F.ly i).n (rTq θ t)`; `rq[t]` is `rTq θ t` as point weights."""
    return dotQ(F.ly[i].n, rq[t])


def fwdOK_parts(F: Fwd) -> dict[str, bool]:
    return {
        "a1_tot_pos": all(0 < t[0] for t in F.tot1),
        "l2_sg_pos": all(0 < x.sg[0] for x in F.l2),
        "am_tot_pos": all(0 < t[0] for t in F.totm),
        "ly_sg_pos": all(0 < x.sg[0] for x in F.ly),
    }


def fwdOK(F: Fwd) -> bool:
    return all(fwdOK_parts(F).values())


# ================================================================ FC/EInst.lean: EBox
def cdivI(n: int, d: int) -> int:
    return -ediv(-n, d)


Opt = int | None


def vcond(w: Sequence[int], t: Opt, j: int) -> bool:
    return False if t is None else t <= w[j]


def thr(S: Sequence[int], w: Sequence[int]) -> list[Opt]:
    out: list[Opt] = [None]
    seen: set[int] = set()
    for j in S:
        if w[j] not in seen:
            seen.add(w[j])
            out.append(w[j])
    return out


def ratioUp(S: Sequence[int], UL: Sequence[int], UH: Sequence[int], LL: Sequence[int], LH: Sequence[int], w: Sequence[int],
            t: Opt) -> int:
    N = 0
    slo = 0
    shi = 0
    for j in S:
        c = vcond(w, t, j)
        lo = UL[j] if c else LL[j]
        hi = UH[j] if c else LH[j]
        N += max(lo * w[j], hi * w[j])
        slo += lo
        shi += hi
    return cdivI(N, slo) if 0 <= N else cdivI(N, shi)


def vtxUp(S: Sequence[int], UL: Sequence[int], UH: Sequence[int], LL: Sequence[int], LH: Sequence[int], w: Sequence[int]) -> int:
    return max(ratioUp(S, UL, UH, LL, LH, w, t) for t in thr(S, w))


def vtxOK(S: Sequence[int], UL: Sequence[int], LL: Sequence[int], w: Sequence[int]) -> bool:
    for t in thr(S, w):
        s = 0
        for j in S:
            s += UL[j] if vcond(w, t, j) else LL[j]
        if not 0 < s:
            return False
    return True


def lpUp(P: int, S: Sequence[int], w: Sequence[int], lo: Sequence[int], hi: Sequence[int], lam: int) -> int:
    return lam + cdivI(sum(max(hi[j] * (w[j] - lam), lo[j] * (w[j] - lam)) for j in S), pow2(P))


# ---------------------------------------------------------------- attention box
def mxR(sp: Sequence[int], rp: Sequence[int], i: int) -> int:
    return max(sp[j] + rp[j] for j in range(i + 1))


def ptI(z: int) -> Iv:
    return (z, z)


def AloI(P: int, sp: Sequence[int], rp: Sequence[int], i: int, j: int) -> Iv:
    return expI(P, ptI(sp[j] - rp[j] - mxR(sp, rp, i))) if j <= i else (0, 0)


def AhiI(P: int, sp: Sequence[int], rp: Sequence[int], i: int, j: int) -> Iv:
    return expI(P, ptI(sp[j] + rp[j] - mxR(sp, rp, i))) if j <= i else (0, 0)


def hiA(P: int, Al: Sequence[Iv], Ah: Sequence[Iv], Sl: Iv, j: int) -> int:
    den = iv_sub(iv_add(Ah[j], Sl), Al[j])
    return min(divI(P, Ah[j], den)[1], pow2(P)) if 0 < den[0] else pow2(P)


def loA(P: int, Al: Sequence[Iv], Ah: Sequence[Iv], Sh: Iv, j: int) -> int:
    den = iv_sub(iv_add(Al[j], Sh), Ah[j])
    return max(divI(P, Al[j], den)[0], 0) if 0 < den[0] else 0


# ---------------------------------------------------------------- frame projections
Tab3 = list[list[IvVec]]           # Fin 8 → Fin 63 → Fin m → Iv


def h1projI(P: int, F: Fwd, H: Tab3, Vt: Tab3, c: Sequence[int], j: int, r: int) -> Iv:
    T = len(c)
    return iv_add(H[c[j]][j][r], dotI(P, F.a1[j], [Vt[c[k]][k][r] for k in range(T)]))


def invI(P: int, F: Fwd, j: int) -> Iv:
    return divI(P, ptI(pow2(P)), F.l2[j].sg)


def nhI(P: int, F: Fwd, H: Tab3, Vt: Tab3, c: Sequence[int], j: int, r: int) -> Iv:
    return iv_mul(P, h1projI(P, F, H, Vt, c, j, r), invI(P, F, j))


# ---------------------------------------------------------------- EIn, ECtx
@dataclass
class EIn:
    """The fields of `EIn` that `Es` reads (al, be, pV, qV, qy, Fq, Fr, UQ, q1, c1 are only used by the hypotheses `EHyp`)."""
    sA: list[Fraction]
    sV: list[Fraction]
    cq: list[Fraction]
    cr: list[Fraction]
    cA: Fraction
    cQ1: Fraction
    c117: Fraction
    cQV: Fraction
    cV: Fraction
    hal: Tab3
    val: Tab3
    hbe: Tab3
    vbe: Tab3
    hpV: Tab3
    vpV: Tab3
    hqy: Tab3
    vqy: Tab3
    hFq: Tab3
    vFq: Tab3
    hFr: Tab3
    vFr: Tab3
    psi: Tab3
    nv1: list[list[int]]
    nRa: list[list[list[IvVec]]]
    nPR: list[list[list[int]]]
    sR: list[list[list[Iv]]]
    nEt: list[list[list[int]]]


@dataclass
class ECtx:
    nal: list[IvVec]
    nbe: list[IvVec]
    phi: list[IvVec]
    nFq: list[IvVec]
    vh: list[IvVec]
    qyp: list[IvVec]
    nnj: list[Iv]


def onePt(P: int) -> Iv:
    return ptI(pow2(P))


def natPt(P: int, n: int) -> Iv:
    return ptI(n * pow2(P))


def nnI(P: int, sg: Iv) -> Iv:
    return mulQ(divI(P, sqrtI(P, iv_sub(sqI(P, sg), epsI(P))), sg), Fraction(8))


def mkCtx(P: int, D: EIn, F: Fwd, c: Sequence[int]) -> ECtx:
    T = len(c)

    def nh(H: Tab3, Vt: Tab3, m: int) -> list[IvVec]:
        return [[nhI(P, F, H, Vt, c, j, r) for r in range(m)] for j in range(T)]
    nal = nh(D.hal, D.val, 16)
    nbe = nh(D.hbe, D.vbe, 16)
    npV = nh(D.hpV, D.vpV, 16)
    nFq = nh(D.hFq, D.vFq, 16)
    nFr = nh(D.hFr, D.vFr, 8)
    phi = [[mulQ(npV[j][r], D.sV[r]) for r in range(16)] for j in range(T)]
    vh = [[iv_add(nFr[j][t], ofQ(P, D.cr[t])) for t in range(8)] for j in range(T)]
    qyp = [[h1projI(P, F, D.hqy, D.vqy, c, j, r) for r in range(16)] for j in range(T)]
    nnj = [nnI(P, F.l2[j].sg) for j in range(T)]
    return ECtx(nal, nbe, phi, nFq, vh, qyp, nnj)


# ---------------------------------------------------------------- the layer-1 gap ν
def offI(F: Fwd, i: int, k: int) -> Iv:
    return (0, 0) if k == prv(i) else F.a1[i][k]


def offRow(F: Fwd, i: int) -> IvVec:
    return [offI(F, i, k) for k in range(len(F.a1))]


def lcI(P: int, D: EIn, F: Fwd, c: Sequence[int], i: int, r: int) -> Iv:
    T = len(c)
    off = offRow(F, i)
    return iv_sub(dotI(P, off, [D.psi[c[k]][k][r] for k in range(T)]),
                  iv_mul(P, sumI(off), D.psi[c[prv(i)]][prv(i)][r]))


def B1I(P: int, D: EIn, F: Fwd, c: Sequence[int], i: int) -> Iv:
    return iv_add(mulQ(sqrtI(P, sumI([sqI(P, lcI(P, D, F, c, i, r)) for r in range(16)])), D.cQ1),
                  mulQ(sumI(offRow(F, i)), 16 * D.c117))


def B2I(P: int, D: EIn, F: Fwd, c: Sequence[int], i: int) -> Iv:
    T = len(c)
    off = offRow(F, i)
    return iv_add(dotI(P, off, [ptI(D.nv1[c[k]][k]) for k in range(T)]),
                  iv_mul(P, sumI(off), ptI(D.nv1[c[prv(i)]][prv(i)])))


def nuI(P: int, D: EIn, F: Fwd, c: Sequence[int], i: int) -> Iv:
    G = minI(B1I(P, D, F, c, i), B2I(P, D, F, c, i))[1]
    a = c[prv(i)]
    b = c[i]
    return minI(iv_add(divI(P, ptI(G), F.l2[i].sg),
                       iv_mul(P, ptI(D.nPR[a][b][i]), absI(iv_sub(invI(P, F, i), divI(P, onePt(P), D.sR[a][b][i]))))),
                natPt(P, 16))


# ---------------------------------------------------------------- score box
def ctrI(P: int, D: EIn, C: ECtx, c: Sequence[int], i: int, j: int) -> Iv:
    a = c[prv(i)]
    b = c[i]
    return dotI(P, [mulQ(iv_sub(C.nal[i][r], D.nRa[a][b][i][r]), D.sA[r]) for r in range(16)], C.nbe[j])


def rvI(P: int, D: EIn, F: Fwd, c: Sequence[int], i: int) -> int:
    return iv_add(mulQ(ptI(nuI(P, D, F, c, i)[1]), D.cA), ptI(D.nEt[c[prv(i)]][c[i]][i]))[1]


def scI(P: int, D: EIn, F: Fwd, C: ECtx, c: Sequence[int], i: int, j: int) -> Iv:
    return iv_add(F.sm[i][j], ctrI(P, D, C, c, i, j))


def spI(sc: Iv) -> int:
    return ediv(sc[0] + sc[1], 2)


def rpI(P: int, rv: int, nn: Iv, sc: Iv) -> int:
    return iv_mul(P, ptI(rv), nn)[1] + max(sc[1] - spI(sc), spI(sc) - sc[0])


# ---------------------------------------------------------------- the E-part at one position
def kS(i: int) -> list[int]:
    return list(range(i + 1))


def lpB(P: int, S: Sequence[int], w: Sequence[int], lo: Sequence[int], hi: Sequence[int]) -> int:
    return min(lpUp(P, S, w, lo, hi, w[k]) for k in S)


@dataclass
class PQ:
    sp: list[int]
    rp: list[int]
    Al: IvVec
    Ah: IvVec
    hi_: list[int]
    lo_: list[int]
    pu: list[int]
    pd: list[int]
    dev: list[int]
    dphi: list[IvVec]
    nvh: list[int]
    nPD: int
    sxl: Iv
    gj: IvVec
    gerr: int
    base: Iv
    Lab: int
    ssum: Iv
    rho2: Iv
    sy64: Iv


def mkPQ(P: int, D: EIn, F: Fwd, C: ECtx, c: Sequence[int], i: int) -> PQ:
    T = len(c)
    S = kS(i)
    rv = rvI(P, D, F, c, i)
    sc = [scI(P, D, F, C, c, i, j) for j in range(T)]
    sp = [spI(sc[j]) for j in range(T)]
    rp = [rpI(P, rv, C.nnj[j], sc[j]) for j in range(T)]
    Al = [AloI(P, sp, rp, i, j) for j in range(T)]
    Ah = [AhiI(P, sp, rp, i, j) for j in range(T)]
    sAl = sumI(Al)
    sAh = sumI(Ah)
    hi_ = [hiA(P, Al, Ah, sAl, j) for j in range(T)]
    lo_ = [loA(P, Al, Ah, sAh, j) for j in range(T)]
    am = F.am[i]
    pu = [max(hi_[j] - am[j][0], 0) for j in range(T)]
    pd = [max(am[j][1] - lo_[j], 0) for j in range(T)]
    tv = min(pow2(P), min(sum(pu[j] for j in S), sum(pd[j] for j in S)))
    phibar = [dotI(P, am, [C.phi[j][r] for j in range(T)]) for r in range(16)]
    dphi = [[iv_sub(C.phi[j][r], phibar[r]) for r in range(16)] for j in range(T)]
    nvh = [iv_add(mulQ(sqrtI(P, sumI([sqI(P, dphi[j][r]) for r in range(16)])), D.cQV), ofQ(P, 8 * D.cV))[1]
           for j in range(T)]
    mv = max(nvh[j] for j in S)
    nPD = (min(cdivI(sum(pu[j] * nvh[j] for j in S), pow2(P)), cdivI(tv * mv, pow2(P))) +
           min(cdivI(sum(pd[j] * nvh[j] for j in S), pow2(P)), cdivI(tv * mv, pow2(P))))
    sy = F.ly[i].sg
    ds = mulQ(ptI(nPD), Fraction(1, 8))
    sxl = iv_sub(sy, ds)
    Y = [iv_add(C.qyp[i][r], dotI(P, am, [iv_add(C.nFq[j][r], ofQ(P, D.cq[r])) for j in range(T)])) for r in range(16)]
    gj = [dotI(P, Y, dphi[j]) for j in range(T)]
    gerr = mulQ(sqrtI(P, iv_mul(P, iv_sub(sqI(P, sy), epsI(P)), natPt(P, 64))), 8 * D.cV)[1]
    base = dotI(P, am, gj)
    dev = [max(pu[j], pd[j]) for j in range(T)]
    dg = cdivI(sum(dev[j] * gerr for j in S), pow2(P))
    UL = [x[0] for x in Ah]
    UH = [x[1] for x in Ah]
    LL = [x[0] for x in Al]
    LH = [x[1] for x in Al]
    vu = vtxUp(S, UL, UH, LL, LH, [x[1] for x in gj])
    vd = vtxUp(S, UL, UH, LL, LH, [-x[0] for x in gj])
    Lab = max(vu - base[0] + dg, vd + base[1] + dg)
    ssum = iv_add(sy, sxl)
    rho2 = iv_add(iv_mul(P, divI(P, iv_mul(P, ptI(Lab), ds), iv_mul(P, iv_mul(P, sy, ssum), natPt(P, 64))), natPt(P, 2)),
                  divI(P, iv_mul(P, ptI(nPD), ptI(nPD)), iv_mul(P, ssum, natPt(P, 64))))
    return PQ(sp, rp, Al, Ah, hi_, lo_, pu, pd, dev, dphi, nvh, nPD, sxl, gj, gerr, base, Lab, ssum, rho2,
              iv_mul(P, sy, natPt(P, 64)))


def wvI(P: int, rq: Sequence[QVec], F: Fwd, C: ECtx, Q: PQ, i: int, t: int, j: int) -> Iv:
    return iv_sub(C.vh[j][t], iv_mul(P, mI(rq, F, i, t), divI(P, Q.gj[j], Q.sy64)))


def werrI(P: int, rq: Sequence[QVec], F: Fwd, Q: PQ, i: int, t: int) -> int:
    return cdivI(absI(divI(P, mI(rq, F, i, t), Q.sy64))[1] * Q.gerr, pow2(P))


def UtI(P: int, rq: Sequence[QVec], F: Fwd, C: ECtx, Q: PQ, i: int, t: int) -> int:
    T = len(F.am)
    S = kS(i)
    wv = [wvI(P, rq, F, C, Q, i, t, j) for j in range(T)]
    basew = dotI(P, F.am[i], wv)
    UL = [x[0] for x in Q.Ah]
    UH = [x[1] for x in Q.Ah]
    LL = [x[0] for x in Q.Al]
    LH = [x[1] for x in Q.Al]
    wh = [x[1] for x in wv]
    wl = [-x[0] for x in wv]
    upv = min(lpB(P, S, wh, Q.lo_, Q.hi_), vtxUp(S, UL, UH, LL, LH, wh))
    dnv = min(lpB(P, S, wl, Q.lo_, Q.hi_), vtxUp(S, UL, UH, LL, LH, wl))
    de = cdivI(sum(Q.dev[j] * werrI(P, rq, F, Q, i, t) for j in S), pow2(P))
    return max(upv - basew[0] + de, dnv + basew[1] + de)


def GtI(P: int, rq: Sequence[QVec], F: Fwd, C: ECtx, Q: PQ, i: int, t: int) -> int:
    return divI(P, iv_add(ptI(UtI(P, rq, F, C, Q, i, t)), iv_mul(P, absI(mI(rq, F, i, t)), Q.rho2)), Q.sxl)[1]


POSOK_NAMES = ("sR_pos", "sxl_pos", "sy64_pos", "sy_ssum_64_pos", "ssum_64_pos", "vtxOK_gj_hi", "vtxOK_neg_gj_lo",
               "vtxOK_wv_all_t")


def posOK_parts(P: int, rq: Sequence[QVec], D: EIn, F: Fwd, C: ECtx, Q: PQ, c: Sequence[int], i: int) -> dict[str, bool]:
    """The eight conjuncts of `posOK`, in order (the Lean `&&` chain; every conjunct is evaluated here)."""
    T = len(c)
    S = kS(i)
    UL = [x[0] for x in Q.Ah]
    LL = [x[0] for x in Q.Al]
    wt = True
    for t in range(8):
        wv = [wvI(P, rq, F, C, Q, i, t, j) for j in range(T)]
        if not (vtxOK(S, UL, LL, [x[1] for x in wv]) and vtxOK(S, UL, LL, [-x[0] for x in wv])):
            wt = False
            break
    vals = (
        0 < D.sR[c[prv(i)]][c[i]][i][0],
        0 < Q.sxl[0],
        0 < Q.sy64[0],
        0 < iv_mul(P, iv_mul(P, F.ly[i].sg, Q.ssum), natPt(P, 64))[0],
        0 < iv_mul(P, Q.ssum, natPt(P, 64))[0],
        vtxOK(S, UL, LL, [x[1] for x in Q.gj]),
        vtxOK(S, UL, LL, [-x[0] for x in Q.gj]),
        wt,
    )
    return dict(zip(POSOK_NAMES, vals, strict=True))


def Epos(P: int, rq: Sequence[QVec], D: EIn, F: Fwd, C: ECtx, c: Sequence[int], i: int) -> tuple[int | None, dict[str, bool], PQ]:
    """`Epos` (value) together with the `posOK` conjuncts and the `PQ` record (diagnostics)."""
    Q = mkPQ(P, D, F, C, c, i)
    parts = posOK_parts(P, rq, D, F, C, Q, c, i)
    if all(parts.values()):
        return max(GtI(P, rq, F, C, Q, i, t) for t in range(8)), parts, Q
    return None, parts, Q


def Bfb(th: L3W) -> Fraction:
    return 16 * max(sum((abs(rTq(th, t, e)) for e in range(th.d)), Fraction(0)) for t in range(8))


def rq_of(th: L3W) -> list[QVec]:
    return [qvec([rTq(th, t, e) for e in range(th.d)]) for t in range(th.K)]


@dataclass
class EsResult:
    atoms_ok: bool
    fwd_ok: bool
    fwd_parts: dict[str, bool]
    epos: dict[int, int | None]
    posok: dict[int, dict[str, bool]]
    es: dict[int, Fraction]
    bfb: Fraction


def Es_ctx(P: int, th: L3W, A: Atoms, sqd: Fraction, D: EIn, c: Sequence[int], positions: Sequence[int]) -> EsResult:
    """`Es P θ V sqd D c i` for each `i` in `positions`, sharing `mkAtoms` (passed in as `A = mkAtoms P θ V sqd`), `fwd`, `mkCtx`.
    `Epos` is evaluated even when the flags fail (diagnostic only); `es` follows the Lean `if`."""
    bfb = Bfb(th)
    aok = atomsOK(A)
    F = fwd(P, th, A, sqd, c)
    fparts = fwdOK_parts(F)
    fok = all(fparts.values())
    C = mkCtx(P, D, F, c)
    rq = rq_of(th)
    epos: dict[int, int | None] = {}
    posok: dict[int, dict[str, bool]] = {}
    es: dict[int, Fraction] = {}
    for i in positions:
        v, parts, _ = Epos(P, rq, D, F, C, c, i)
        epos[i] = v
        posok[i] = parts
        if aok and fok:
            es[i] = min(Fraction(v, pow2(P)), bfb) if v is not None else bfb
        else:
            es[i] = bfb
    return EsResult(aok, fok, fparts, epos, posok, es, bfb)


# ================================================================ Lean data loaders
_TOK = re.compile(r"\[|\]|-?0x[0-9A-Fa-f]+|-?\d+")
_ENDS = ("\n\n", "\n/--", "\ndef ", "\nnoncomputable ", "\ntheorem ", "\nend ", "\n@[")
_cache: dict[Path, str] = {}

Lit = int | list["Lit"]


def _text(path: Path) -> str:
    if path not in _cache:
        _cache[path] = path.read_text()
    return _cache[path]


def _region(path: Path, name: str) -> str:
    txt = _text(path)
    m = re.search(r"(?m)^(?:noncomputable )?def " + re.escape(name) + r" :", txt)
    if m is None:
        raise KeyError(f"{name} not in {path}")
    a = txt.index(":=", m.end()) + 2
    b = min((k for k in (txt.find(e, a) for e in _ENDS) if k >= 0), default=len(txt))
    return txt[a:b]


def _int(tok: str) -> int:
    return int(tok, 16) if "x" in tok else int(tok, 10)


def lit(path: Path, name: str) -> Lit:
    """Parse the literal (an integer, or nested lists of integers) of `def name : … := literal`."""
    reg = _region(path, name)
    stack: list[list[Lit]] = [[]]
    for m in _TOK.finditer(reg):
        t = m.group(0)
        if t == "[":
            stack.append([])
        elif t == "]":
            top = stack.pop()
            stack[-1].append(top)
        else:
            stack[-1].append(_int(t))
    out = stack[0]
    if len(out) != 1:
        raise ValueError(f"{name}: unexpected literal shape")
    return out[0]


def lint(path: Path, name: str) -> int:
    v = lit(path, name)
    assert isinstance(v, int)
    return v


def l1(path: Path, name: str) -> list[int]:
    v = lit(path, name)
    assert isinstance(v, list) and all(isinstance(x, int) for x in v)
    return [x for x in v if isinstance(x, int)]


def l2(path: Path, name: str) -> list[list[int]]:
    v = lit(path, name)
    assert isinstance(v, list)
    out: list[list[int]] = []
    for row in v:
        assert isinstance(row, list)
        out.append([x for x in row if isinstance(x, int)])
    return out


def getD1(L: Sequence[int], n: int) -> int:
    return L[n] if 0 <= n < len(L) else 0


def getD2(L: Sequence[Sequence[int]], a: int, f: int) -> int:
    return getD1(L[a], f) if 0 <= a < len(L) else 0


def mat(L: Sequence[Sequence[int]], s: int, m: int, n: int) -> list[list[Fraction]]:
    """`fun a f => ((L.getD a []).getD f 0 : ℚ) / 2 ^ s` on `Fin m → Fin n`."""
    return [[Fraction(getD2(L, a, f), pow2(s)) for f in range(n)] for a in range(m)]


def vec(L: Sequence[int], s: int, n: int) -> list[Fraction]:
    return [Fraction(getD1(L, e), pow2(s)) for e in range(n)]


def load_theta0() -> tuple[L3W, list[list[Fraction]]]:
    """`W.θ0 : L3W 8 63 64` and `W.V0` (FC/W0.lean; layer-1 fields from `A8.D0.θ`, `L1Data.θ` in ExplainDefs.lean)."""
    W0 = LEAN / "FC" / "W0.lean"
    A8 = LEAN / "A8" / "Data.lean"
    K, T, d = 8, 63, 64
    sx, sg, sb, sq, sk = 38, 27, 32, 36, 37            # A8.D0: sx sg sb sq sk
    eI, pI = l2(A8, "D0_eI"), l2(A8, "D0_pI")
    th = L3W(
        K, T, d,
        E=mat(eI, sx, K, d), P=mat(pI, sx, T, d),
        g=vec(l1(A8, "D0_gI"), sg, d), b=vec(l1(A8, "D0_bI"), sb, d),
        Wq=mat(l2(A8, "D0_qI"), sq, d, d), Wk=mat(l2(A8, "D0_kI"), sk, d, d),
        Wv=mat(l2(W0, "S0_Wv"), 38, d, d), Wo=mat(l2(W0, "S0_Wo"), 38, d, d),
        g2=vec(l1(W0, "S0_g2"), 26, d), b2=vec(l1(W0, "S0_b2"), 35, d),
        Wq2=mat(l2(W0, "S0_Wq2"), 39, d, d), Wk2=mat(l2(W0, "S0_Wk2"), 35, d, d),
        Wv2=mat(l2(W0, "S0_Wv2"), 40, d, d), Wo2=mat(l2(W0, "S0_Wo2"), 36, d, d),
        gf=vec(l1(W0, "S0_gf"), 32, d), bf=vec(l1(W0, "S0_bf"), 31, d),
        U=mat(l2(W0, "S0_U"), 36, d, K))
    V0 = mat(l2(W0, "S0_Vp"), 66, d, 16)
    return th, V0


# ---------------------------------------------------------------- FC/TabChk.lean and the table decoders of FC/EInst.lean
def unpk(WB: int, OFF: int, k: int, n: int) -> list[int]:
    out: list[int] = []
    m = pow2(WB)
    for _ in range(k):
        out.append((n % m) - OFF)
        n //= m
    return out


def lsum(L: Sequence[int]) -> int:
    return sum(L)


def cent64(v: Sequence[int]) -> list[int]:
    s = lsum(v)
    return [64 * x - s for x in v]


def hadL(g: Sequence[int], c: Sequence[int]) -> list[int]:
    return [a * b for a, b in zip(g, c)]          # List.zipWith truncates to the shorter list


def ucol(U: Sequence[Sequence[int]], t: int) -> list[int]:
    return [8 * getD1(row, t) - lsum(row) for row in U]


def tQ(WB: int, OFF: int, np_: int, Pl: Sequence[int], SB: int, n: int, k: int) -> Fraction:
    return Fraction(getD1(unpk(WB, OFF, np_, getD1(Pl, n)), k), pow2(SB))


def ivR(P: int, c: Fraction, r: Fraction) -> Iv:
    return (floorq((c - r) * pow2(P)), ceilq((c + r) * pow2(P)))


def upR(P: int, c: Fraction, r: Fraction) -> int:
    return ceilq((c + r) * pow2(P))


def qcol(L: Sequence[Sequence[int]], s: int, e: int, r: int) -> Fraction:
    """`qcol L s e r = ((L.getD r []).getD e 0 : ℚ) / 2 ^ s`."""
    return Fraction(getD2(L, r, e), pow2(s))


# (H SB, V SB, column scale) of the six column-table pairs of `D0` (FC/T0/EInst.lean, `hal` … `vFr`).
_COLTABS = {"al": (73, 73, 64), "be": (70, 71, 65), "pV": (72, 73, 65), "qy": (72, 73, 70), "Fq": (76, 75, 172),
            "Fr": (71, 74, 179)}


def load_D0(th: L3W, log: Callable[[str], None] | None = None) -> EIn:
    T0 = LEAN / "FC" / "T0"
    Fr, VF, PF, RF, EF, GF = (T0 / f for f in ("Frames.lean", "VFrames.lean", "PFrames.lean", "RFrames.lean", "EFrames.lean",
                                                 "GFrames.lean"))
    P = 64
    K, T, d = 8, 63, 64
    tabs: dict[str, Tab3] = {}
    for nm, (hsb, vsb, cs) in _COLTABS.items():
        np_ = 8 if nm == "Fr" else 16
        HP = l1(T0 / f"H_{nm}_D.lean", f"HP_{nm}")
        VP = l1(T0 / f"V_{nm}_D.lean", f"VP_{nm}")
        hWB, hOFF, hR = lint(Fr, f"H_{nm}_WB"), lint(Fr, f"H_{nm}_OFF"), lint(Fr, f"H_{nm}_RADN")
        vWB, vOFF, vR = lint(VF, f"V_{nm}_WB"), lint(VF, f"V_{nm}_OFF"), lint(VF, f"V_{nm}_RADN")
        # hX := ivR 64 (tQ H_WB H_OFF np HP hsb (x*63+j) r) (H_RADN / ((64 * 2^38 * 2^cs) * 2^hsb))
        hrad = Fraction(hR, (64 * pow2(38) * pow2(cs)) * pow2(hsb))
        # vX := ivR 64 (tQ V_WB V_OFF np VP vsb (x*63+j) r)
        #              (V_RADN / 2^(vsb + (32 + (38 + (38 + (6 + cs)))) + (27 + (6 + 38) + (38 + (38 + (6 + cs))))))
        vrad = Fraction(vR, pow2(vsb + (32 + (38 + (38 + (6 + cs)))) + (27 + (6 + 38) + (38 + (38 + (6 + cs))))))
        tabs["h" + nm] = [[[ivR(P, tQ(hWB, hOFF, np_, HP, hsb, x * 63 + j, r), hrad) for r in range(np_)] for j in range(T)]
                          for x in range(K)]
        tabs["v" + nm] = [[[ivR(P, tQ(vWB, vOFF, np_, VP, vsb, x * 63 + j, r), vrad) for r in range(np_)] for j in range(T)]
                          for x in range(K)]
        if log:
            log(f"D0: tables {nm} decoded")
    PP = l1(T0 / "P_D.lean", "PP")
    pWB, pOFF, pRP, pRV = lint(PF, "P_WB"), lint(PF, "P_OFF"), lint(PF, "P_RP"), lint(PF, "P_RV")
    psi = [[[ivR(P, tQ(pWB, pOFF, 20, PP, 80, x * 63 + k, 4 + r), Fraction(pRP, pow2(80))) for r in range(16)]
            for k in range(T)] for x in range(K)]
    nv1 = [[upR(P, tQ(pWB, pOFF, 20, PP, 63, x * 63 + k, 3), Fraction(pRV, pow2(63))) for k in range(T)] for x in range(K)]
    RP = l1(T0 / "R_D.lean", "RP")
    rWB, rOFF, rRA, rRN, rRS = (lint(RF, n) for n in ("R_WB", "R_OFF", "R_RA", "R_RN", "R_RS"))
    nRa: list[list[list[IvVec]]] = []
    nPR: list[list[list[int]]] = []
    sR: list[list[list[Iv]]] = []
    for a in range(K):
        nRa.append([]); nPR.append([]); sR.append([])
        for b in range(K):
            nRa[a].append([]); nPR[a].append([]); sR[a].append([])
            for i in range(T):
                n = a * 504 + b * 63 + i
                rec = unpk(rWB, rOFF, 23, getD1(RP, n))

                def tq(SB: int, k: int) -> Fraction:
                    return Fraction(getD1(rec, k), pow2(SB))        # = tQ R_WB R_OFF 23 RP SB n k
                nRa[a][b].append([ivR(P, tq(73, 7 + r), Fraction(rRA, pow2(73))) for r in range(16)])
                nPR[a][b].append(upR(P, tq(62, 6), Fraction(rRN, pow2(62))))
                sR[a][b].append(ivR(P, tq(65, 5), Fraction(rRS, pow2(65))))
    if log:
        log("D0: R tables decoded")
    E2P = l1(T0 / "E_D.lean", "E2P")
    eWB, eOFF, eRE = lint(EF, "E2_WB"), lint(EF, "E2_OFF"), lint(EF, "E_RE")
    nEt = [[[upR(P, tQ(eWB, eOFF, 3, E2P, 78, 504 * a + 63 * b + i, 2), Fraction(eRE, pow2(78))) for i in range(T)]
            for b in range(K)] for a in range(K)]
    if log:
        log("D0: E table decoded")
    SA, SV = l1(GF, "SA"), l1(GF, "SV")
    cA, c1, cV = lint(GF, "cA"), lint(GF, "c1"), lint(GF, "cV")
    QV = l2(Fr, "QV")
    QY = [cent64(v) for v in QV]
    U0 = l2(LEAN / "FC" / "W0.lean", "S0_U")
    gf0 = l1(LEAN / "FC" / "W0.lean", "S0_gf")
    RQ = [cent64(hadL(gf0, ucol(U0, t))) for t in range(8)]
    # Wv2 Wo2 contraction: (∑ f, Wv2 e f * ∑ g, Wo2 f g * col g)
    Wv2, Wo2 = th.Wv2, th.Wo2

    def frame_c(colv: list[Fraction]) -> Fraction:
        inner = [sum((Wo2[f][g] * colv[g] for g in range(d)), Fraction(0)) for f in range(d)]
        return sum((th.b2[e] * sum((Wv2[e][f] * inner[f] for f in range(d)), Fraction(0)) for e in range(d)), Fraction(0))
    cq = [frame_c([qcol(QY, 70, g, r) for g in range(d)]) for r in range(16)]
    cr = [frame_c([qcol(RQ, 77, g, t) for g in range(d)]) for t in range(8)]
    cQ = Fraction(281474976992131, pow2(48))
    return EIn(
        sA=[Fraction(getD1(SA, r), pow2(59)) for r in range(16)],
        sV=[Fraction(getD1(SV, r), pow2(56)) for r in range(16)],
        cq=cq, cr=cr,
        cA=Fraction(cA, pow2(56)), cQ1=cQ, c117=Fraction(c1, pow2(57)), cQV=cQ, cV=Fraction(cV, pow2(56)),
        hal=tabs["hal"], val=tabs["val"], hbe=tabs["hbe"], vbe=tabs["vbe"], hpV=tabs["hpV"], vpV=tabs["vpV"],
        hqy=tabs["hqy"], vqy=tabs["vqy"], hFq=tabs["hFq"], vFq=tabs["vFq"], hFr=tabs["hFr"], vFr=tabs["vFr"],
        psi=psi, nv1=nv1, nRa=nRa, nPR=nPR, sR=sR, nEt=nEt)


if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)


# ---------------------------------------------------------------- seed-generic loaders (FC7 for seeds 0 and 1)
def _a8_path(s: int) -> Path:
    return LEAN / "A8" / ("Data.lean" if s == 0 else f"S{s}/Data.lean")


def _block(path: Path, head: str) -> str:
    txt = path.read_text()
    i = txt.index(head)
    j = txt.find("\n\n", i)
    return txt[i:j if j >= 0 else len(txt)]


def load_theta(s: int) -> tuple[L3W, list[list[Fraction]]]:
    """`W.θ{s}` and `W.V{s}`: every scale is read from FC/W{s}.lean and the `A8.D{s}` record (no seed constants here)."""
    Wf = LEAN / "FC" / f"W{s}.lean"
    A8 = _a8_path(s)
    K, T, d = 8, 63, 64
    blk = _block(A8, f"noncomputable def D{s} : X.L1Data")
    sc = {k: int(v) for k, v in re.findall(r"^  (s[xgbqk]) := (\d+)$", blk, re.M)}
    wt = Wf.read_text()
    ws = {f: int(e) for f, e in re.findall(r"^\s*\{?\s*(?:toL2W := \{ A8\.D\d+\.θ with\s*)?(\w+) := fun [^\n]*?S\d+_\w+[^\n]*?/ 2 \^ (\d+)", wt, re.M)}
    vp = int(re.search(rf"def V{s} : [^\n]*S{s}_Vp[^\n]*/ 2 \^ (\d+)", wt).group(1))    # type: ignore[union-attr]
    p = f"D{s}_"
    th = L3W(
        K, T, d,
        E=mat(l2(A8, p + "eI"), sc["sx"], K, d), P=mat(l2(A8, p + "pI"), sc["sx"], T, d),
        g=vec(l1(A8, p + "gI"), sc["sg"], d), b=vec(l1(A8, p + "bI"), sc["sb"], d),
        Wq=mat(l2(A8, p + "qI"), sc["sq"], d, d), Wk=mat(l2(A8, p + "kI"), sc["sk"], d, d),
        Wv=mat(l2(Wf, f"S{s}_Wv"), ws["Wv"], d, d), Wo=mat(l2(Wf, f"S{s}_Wo"), ws["Wo"], d, d),
        g2=vec(l1(Wf, f"S{s}_g2"), ws["g2"], d), b2=vec(l1(Wf, f"S{s}_b2"), ws["b2"], d),
        Wq2=mat(l2(Wf, f"S{s}_Wq2"), ws["Wq2"], d, d), Wk2=mat(l2(Wf, f"S{s}_Wk2"), ws["Wk2"], d, d),
        Wv2=mat(l2(Wf, f"S{s}_Wv2"), ws["Wv2"], d, d), Wo2=mat(l2(Wf, f"S{s}_Wo2"), ws["Wo2"], d, d),
        gf=vec(l1(Wf, f"S{s}_gf"), ws["gf"], d), bf=vec(l1(Wf, f"S{s}_bf"), ws["bf"], d),
        U=mat(l2(Wf, f"S{s}_U"), ws["U"], d, K))
    return th, mat(l2(Wf, f"S{s}_Vp"), vp, d, 16)


def w_scales(s: int) -> dict[str, int]:
    """the dyadic scales of the layer-2 weight lists of FC/W{s}.lean, e.g. {'Wk2': 35, ...}."""
    wt = (LEAN / "FC" / f"W{s}.lean").read_text()
    out = {f: int(e) for f, e in re.findall(r"(\w+) := fun [^\n]*?S\d+_\w+[^\n]*?/ 2 \^ (\d+)", wt)}
    out["Vp"] = int(re.search(rf"def V{s} : [^\n]*S{s}_Vp[^\n]*/ 2 \^ (\d+)", wt).group(1))   # type: ignore[union-attr]
    return out


def a8_scales(s: int) -> dict[str, int]:
    blk = _block(_a8_path(s), f"noncomputable def D{s} : X.L1Data")
    return {k: int(v) for k, v in re.findall(r"^  (s[xgbqk]) := (\d+)$", blk, re.M)}


_ARITH = re.compile(r"[A-Za-z_][A-Za-z_0-9]*|\d+|[()+*/^\-]|\s+")


def _qexpr(e: str, env: dict[str, int]) -> Fraction:
    """exact value of a Lean arithmetic expression over ℚ (`+ - * / ^`, names from `env`)."""
    out = []
    pos = 0
    for m in _ARITH.finditer(e):
        if m.start() != pos:
            raise ValueError(f"bad token in {e!r}")
        pos = m.end()
        t = m.group(0)
        if t.isspace():
            continue
        if t[0].isdigit():
            out.append(f"_F({t})")
        elif t[0].isalpha() or t[0] == "_":
            out.append(f"_F({env[t]})")
        elif t == "^":
            out.append("**")
        else:
            out.append(t)
    if pos != len(e):
        raise ValueError(f"bad token in {e!r}")
    return Fraction(eval("".join(out), {"__builtins__": {}, "_F": Fraction}))  # noqa: S307 (tokens checked above)


def load_D(s: int, th: L3W, log: Callable[[str], None] | None = None) -> EIn:
    """`D{s}` of FC/T{s}/EDef.lean (HA-008 option A), read field by field from its definition (scales, table layouts, radii)."""
    Td = LEAN / "FC" / f"T{s}"
    blk = _block(Td / "EDef.lean", f"noncomputable def D{s} : EIn where")
    fld = dict(re.findall(r"^  (\w+) := (.*)$", blk, re.M))
    small = [Td / f for f in ("Frames.lean", "VFrames.lean", "PFrames.lean", "RFrames.lean", "EFrames.lean", "GFrames.lean")]
    cache: dict[str, object] = {}

    def const(name: str) -> object:
        if name not in cache:
            for f in small + sorted(Td.glob("*_D.lean")):
                if re.search(rf"^(?:noncomputable )?def {name} :", f.read_text(), re.M):
                    cache[name] = lit(f, name)
                    break
            else:
                raise KeyError(name)
        return cache[name]

    P = 64
    K, T = 8, 63
    pat = re.compile(r"fun ([\w ]+) => (ivR|upR) 64 \(tQ (\w+) (\w+) (\d+) (\w+) (\d+) \(([^()]*)\) (\d+|\w+\.val|\([^()]*\))\) \((.*)\)$")

    def table(name: str) -> object:
        m = pat.fullmatch(fld[name])
        assert m, (name, fld[name])
        vs, kind, wb, off, np_, arr, sb, idx, kk, rad = m.groups()
        vars_ = vs.split()
        WB, OFF, ARR = int(const(wb)), int(const(off)), const(arr)       # type: ignore[call-overload]
        assert isinstance(ARR, list)
        R = _qexpr(rad, {n: int(const(n)) for n in re.findall(r"[A-Za-z_]\w*", rad)})   # type: ignore[call-overload]
        fi = eval("lambda " + ",".join(vars_) + ": " + idx.replace(".val", ""), {"__builtins__": {}})   # noqa: S307
        fk = eval("lambda " + ",".join(vars_) + ": " + kk.replace(".val", ""), {"__builtins__": {}})    # noqa: S307
        npi, sbi = int(np_), int(sb)
        memo: dict[int, list[int]] = {}

        def ent(*a: int) -> Iv | int:
            n = fi(*a)
            if n not in memo:
                memo[n] = unpk(WB, OFF, npi, getD1(ARR, n))
            q = Fraction(getD1(memo[n], fk(*a)), pow2(sbi))
            return ivR(P, q, R) if kind == "ivR" else upR(P, q, R)
        dims = {"x": K, "a": K, "b": K, "j": T, "k": T, "i": T, "r": npi if npi <= 16 else 16}
        if name == "psi":
            dims["r"] = 16
        if name == "nRa":
            dims["r"] = 16

        def build(i: int, args: tuple[int, ...]) -> object:
            if i == len(vars_):
                return ent(*args)
            return [build(i + 1, args + (v,)) for v in range(dims[vars_[i]])]
        return build(0, ())

    tabs = {}
    for nm in ("hal", "val", "hbe", "vbe", "hpV", "vpV", "hqy", "vqy", "hFq", "vFq", "hFr", "vFr"):
        tabs[nm] = table(nm)
        if log:
            log(f"D{s}: table {nm} decoded")
    rest = {nm: table(nm) for nm in ("psi", "nv1", "nRa", "nPR", "sR", "nEt")}

    def scl(name: str, pat_: str) -> int:
        return int(re.search(pat_, fld[name]).group(1))          # type: ignore[union-attr]
    SA, SV = const("SA"), const("SV")
    cA, c1, cV = int(const("cA")), int(const("c1")), int(const("cV"))   # type: ignore[call-overload]
    QV = const("QV")
    assert isinstance(QV, list) and isinstance(SA, list) and isinstance(SV, list)
    QY = [cent64(v) for v in QV]
    Wf = LEAN / "FC" / f"W{s}.lean"
    U0, gf0 = l2(Wf, f"S{s}_U"), l1(Wf, f"S{s}_gf")
    RQ = [cent64(hadL(gf0, ucol(U0, t))) for t in range(8)]
    d = 64
    Wv2, Wo2 = th.Wv2, th.Wo2

    def frame_c(colv: list[Fraction]) -> Fraction:
        inner = [sum((Wo2[f][g] * colv[g] for g in range(d)), Fraction(0)) for f in range(d)]
        return sum((th.b2[e] * sum((Wv2[e][f] * inner[f] for f in range(d)), Fraction(0)) for e in range(d)), Fraction(0))
    sqy = scl("cq", r"qcol \(m := 16\) QY (\d+) g r")
    srq = scl("cr", r"qcol \(m := 8\) RQ (\d+) g t")
    cq = [frame_c([qcol(QY, sqy, g, r) for g in range(d)]) for r in range(16)]
    cr = [frame_c([qcol(RQ, srq, g, t) for g in range(d)]) for t in range(8)]
    return EIn(
        sA=[Fraction(getD1(SA, r), pow2(scl("sA", r"/ 2 \^ (\d+)"))) for r in range(16)],
        sV=[Fraction(getD1(SV, r), pow2(scl("sV", r"/ 2 \^ (\d+)"))) for r in range(16)],
        cq=cq, cr=cr,
        cA=Fraction(cA, pow2(scl("cA", r"/ 2 \^ (\d+)"))), cQ1=_qexpr(fld["cQ1"], {}),
        c117=Fraction(c1, pow2(scl("c117", r"/ 2 \^ (\d+)"))), cQV=_qexpr(fld["cQV"], {}),
        cV=Fraction(cV, pow2(scl("cV", r"/ 2 \^ (\d+)"))),
        hal=tabs["hal"], val=tabs["val"], hbe=tabs["hbe"], vbe=tabs["vbe"], hpV=tabs["hpV"], vpV=tabs["vpV"],   # type: ignore[arg-type]
        hqy=tabs["hqy"], vqy=tabs["vqy"], hFq=tabs["hFq"], vFq=tabs["vFq"], hFr=tabs["hFr"], vFr=tabs["vFr"],   # type: ignore[arg-type]
        psi=rest["psi"], nv1=rest["nv1"], nRa=rest["nRa"], nPR=rest["nPR"], sR=rest["sR"], nEt=rest["nEt"])     # type: ignore[arg-type]
