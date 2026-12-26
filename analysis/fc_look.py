"""FC_PREREG §5 DECISION look k: draw the pre-registered sample, append it to the decision ledger, then evaluate the frozen E.

The procedure is FC_PREREG §5, read as recorded in explain/AMENDMENTS.md FC-LOOK1-PLAN before any draw:
  h_k     = sha256("<FC0 sha>" + "FC-look" + str(k)) (lowercase hex); FC0 sha from results/fc0_commit.txt
  stream  = 1_000_000 + int(h_k[:8], 16); documents 0 .. n-1 (universe of the seed's checkpoint config)
  clean   = {1 <= i <= I*} minus late(seed) (results/explain/e5-a0-s{seed}.json); I* from FC-ISTAR-1
  pos[d]  = numpy.random.default_rng(int(h_k[8:24], 16) + seed).choice(clean, size=n)[d]   (one position per document)
  ledger  = results/decision_ledger.jsonl: the I* entry before the first draw, then one entry per (look, seed) with the
            sha256 of the sample, written before any E is evaluated on it
  E       = the Lean evaluator E_s (FC/T<s>/EDef.lean) through its exact transliteration fiveax/fc/e_mirror.py (author, 2026-12-25)
  cover   = #{E <= 1/2} / n (exact rational comparison); lower = one-sided exact Clopper-Pearson bound at level alpha_k
  GO      = lower > 0.80 on both design seeds (0 and 1); seeds 2-4 are a separate confirmation call (FC_PREREG §5)
Reported with it (not part of the GO rule): violations err > E with err = max_y |cgap(net, M'2)_y| in float64 (M'2 with the
stored projection V_s, FC-A3/FC-A4), and the fallback rate (E_s = Bfb, i.e. Epos returned none).

usage:
  fc_look.py --look 1 --seeds 0 1 [--jobs 4]                DECISION (stream from h_1; writes the ledger, results/fc-look1-*.json)
  fc_look.py --diag N --seeds 0 1 [--jobs 4]                DIAGNOSTICS dry run on stream 8 docs 0..N-1 (no ledger; results/explain/)
  fc_look.py --look 1 --audit-docs                          print the FC7 audit documents of look 1 (no draw of positions, no E)
"""
from __future__ import annotations

import argparse
import hashlib
import json
import multiprocessing as mp
import subprocess
import sys
import time
from fractions import Fraction
from pathlib import Path
from typing import Any

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "analysis"))

T = 63
ISTAR = 56                       # explain/AMENDMENTS.md FC-ISTAR-1 (a0_l2b_56 CI-checked in run 51814981067 before look 1)
N_DEC = 10_000                   # FC_PREREG §5: documents 0 .. 9,999, one clean position each
ALPHA = {1: 0.01, 2: 0.015, 3: 0.025}
THRESH = Fraction(1, 2)
GO_LOWER = 0.80
N_AUDIT = 64                     # FC_PREREG §5 FC7: 64 contexts per seed, all positions 1 .. I*
LEDGER = ROOT / "results/decision_ledger.jsonl"


def fc0_sha() -> str:
    s = (ROOT / "results/fc0_commit.txt").read_text().split()[0].strip()
    assert len(s) == 40 and all(ch in "0123456789abcdef" for ch in s), s
    return s


def h_look(k: int) -> str:
    return hashlib.sha256((fc0_sha() + "FC-look" + str(k)).encode()).hexdigest()


def look_stream(k: int) -> int:
    return 1_000_000 + int(h_look(k)[:8], 16)


def universe_cfg(seed: int) -> Any:
    import yaml
    from fiveax.data import universe
    return universe.UniverseConfig(**yaml.safe_load(open(ROOT / f"explain/checkpoints/a0-s{seed}/config.yaml"))["universe"])


def docs(seed: int, stream: int, n: int) -> np.ndarray:
    from fiveax.data import universe
    X = universe.corpus(universe_cfg(seed), n, stream=stream)[0][:, :T]
    assert X.shape == (n, T) and X.min() >= 0 and X.max() < 8
    return X


def clean_set(seed: int, istar: int = ISTAR) -> np.ndarray:
    late = set(json.load(open(ROOT / f"results/explain/e5-a0-s{seed}.json"))["late_positions"])
    return np.array([i for i in range(1, istar + 1) if i not in late])


def positions(k: int, seed: int, n: int, istar: int = ISTAR) -> np.ndarray:
    return np.random.default_rng(int(h_look(k)[8:24], 16) + seed).choice(clean_set(seed, istar), size=n)


def audit_docs(k: int) -> list[int]:
    """FC7 audit contexts (FC_PREREG §5, read in FC-LOOK1-PLAN): documents 0 .. 63 of the look-k stream, the same documents
    for every seed, all positions 1 .. I*."""
    return list(range(N_AUDIT))


def sample_sha(k: int, seed: int, stream: int, istar: int, X: np.ndarray, pos: np.ndarray) -> str:
    blob = json.dumps({"look": k, "seed": seed, "stream": stream, "istar": istar, "pos": [int(p) for p in pos],
                       "tokens": X.astype(int).tolist()}, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(blob.encode()).hexdigest()


def cp_lower(kk: int, n: int, alpha: float) -> float:
    """exact one-sided Clopper-Pearson lower bound at level alpha (0 when kk = 0)."""
    from scipy.stats import beta
    return 0.0 if kk == 0 else float(beta.ppf(alpha, kk, n - kk + 1))


def head() -> str:
    return subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT, capture_output=True, text=True).stdout.strip()


def ledger_rows() -> list[dict[str, Any]]:
    if not LEDGER.exists():
        return []
    return [json.loads(line) for line in LEDGER.read_text().splitlines() if line.strip()]


def ledger_append(row: dict[str, Any]) -> None:
    with open(LEDGER, "a") as f:
        f.write(json.dumps(row, sort_keys=True) + "\n")


# --------------------------------------------------------------------------------------------- the network's true error
class ErrModel:
    """err(c, i) = max_y |cgap(net, M'2)_y| in float64: net = x_l2_common.fwd; M'2 = exact layer 1, query q_tok + q_pos plus
    E_str V V^T with the stored projection V = W.V<s> (FC-A3/FC-A4), exact layer-2 keys and values, LN_f, unembedding."""

    def __init__(self, seed: int, V: list[list[Fraction]]) -> None:
        import x_l2_common as xc
        self.xc = xc
        C = xc.load(seed); self.C = C; w, R = C.w, C.R; d = 64
        self.g2, self.b2 = w.ln[1]; self.gf, self.bf = w.ln[2]; self.WvWo = w.Wv[1] @ w.Wo[1]
        Q2 = R.Q2[:, :, :T]; K = C.K
        qM = np.broadcast_to(R.q_tok[None, :, None] + R.q_pos[None, None, :T], (K, K, T, d)); Estr = Q2 - qM
        Vp = np.array([[float(v) for v in row] for row in V])                          # 64 x 16
        self.q = qM + ((Estr.reshape(-1, d) @ Vp) @ Vp.T).reshape(Estr.shape)          # M'2 query per atom (x_{i-1}, x_i, i)

    def err(self, x: np.ndarray) -> np.ndarray:
        xc, C, w = self.xc, self.C, self.C.w
        n = len(x); pv = np.concatenate([x[:, :1], x[:, :-1]], 1); jj = np.broadcast_to(np.arange(T), x.shape)
        f = xc.fwd(C, x); h1 = f["h1"]
        u2 = xc.lnz(h1, self.g2, self.b2)[0]; kx = u2 @ w.Wk[1]; V2 = u2 @ self.WvWo
        sm = np.einsum("nid,njd->nij", self.q[pv, x, jj], kx); am = xc.softmax_causal(sm); y = h1 + am @ V2
        from fiveax.explain.mech import eps
        return np.asarray(eps(f["logits"], xc.lnz(y, self.gf, self.bf)[0] @ w.U))  # [n, T]


# --------------------------------------------------------------------------------------------- E through the mirror
_G: dict[str, Any] = {}


def _init_seed(seed: int) -> None:
    from fiveax.fc import e_mirror as em
    th, V = em.load_theta(seed)
    D = em.load_D(seed, th)
    A = em.mkAtoms(64, th, V, Fraction(8))
    assert em.atomsOK(A), "atomsOK failed"
    _G.update(em=em, th=th, V=V, D=D, A=A, bfb=em.Bfb(th), seed=seed)


def _E_one(arg: tuple[list[int], int]) -> tuple[str, bool]:
    c, i = arg
    em = _G["em"]
    R = em.Es_ctx(64, _G["th"], _G["A"], Fraction(8), _G["D"], c, [i])
    e = R.es[i]
    return f"{e.numerator}/{e.denominator}", bool(e == _G["bfb"])


def evaluate(seed: int, X: np.ndarray, pos: np.ndarray, jobs: int, log: Any) -> dict[str, Any]:
    _init_seed(seed)
    log(f"seed {seed}: mirror loaded (Bfb = {float(_G['bfb']):.6g}); evaluating {len(pos)} pairs on {jobs} processes")
    args = [([int(t) for t in X[d]], int(pos[d])) for d in range(len(pos))]
    t0 = time.time(); out: list[tuple[str, bool]] = []
    with mp.get_context("fork").Pool(jobs) as pool:
        for r in pool.imap(_E_one, args, chunksize=8):
            out.append(r)
            if len(out) % 1000 == 0:
                log(f"  seed {seed}: {len(out)} pairs, {time.time() - t0:.0f}s")
    Eq = [Fraction(s) for s, _ in out]
    fb = np.array([b for _, b in out])
    em_ = ErrModel(seed, _G["V"])
    err = np.concatenate([em_.err(X[s:s + 256]) for s in range(0, len(X), 256)])[np.arange(len(pos)), pos]
    Ef = np.array([float(e) for e in Eq])
    n = len(pos); kk = int(sum(e <= THRESH for e in Eq))
    return dict(seed=seed, n=n, covered=kk, coverage=kk / n, fallback=int(fb.sum()), fallback_rate=float(fb.mean()),
                violations=int((err > Ef).sum()), violations_tol1e9=int((err > Ef + 1e-9).sum()),
                min_E_minus_err=float((Ef - err).min()), max_err_over_E=float((err / Ef).max()),
                E_quantiles=[float(v) for v in np.quantile(Ef, [0.1, 0.5, 0.85, 0.9, 0.99])], seconds=time.time() - t0,
                pairs=[dict(doc=d, i=int(pos[d]), E=out[d][0], E_float=float(Ef[d]), fallback=bool(fb[d]), err=float(err[d]))
                       for d in range(n)])


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--look", type=int)
    ap.add_argument("--diag", type=int, help="DIAGNOSTICS dry run: stream 8, documents 0 .. N-1")
    ap.add_argument("--seeds", type=int, nargs="+", default=[0, 1])
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--audit-docs", action="store_true")
    ap.add_argument("--reeval", help="re-evaluate an already-drawn look under an amendment (e.g. FC-AMEND-FR): never draws; "
                                      "ledger event 'reeval'; writes results/fc-look<k>-s<seeds>-<REEVAL>.json")
    a = ap.parse_args()
    t00 = time.time()
    log = lambda m: print(f"[{time.time() - t00:7.1f}s] {m}", flush=True)
    if a.audit_docs:
        print(json.dumps({"look": a.look, "stream": look_stream(a.look), "docs": audit_docs(a.look), "positions": [1, ISTAR]}))
        return
    if a.diag:
        stream, n, k, alpha, tag = 8, a.diag, 0, ALPHA[1], "DIAG"
    else:
        assert a.look in ALPHA, "look must be 1, 2 or 3"
        k, alpha, n, stream, tag = a.look, ALPHA[a.look], N_DEC, look_stream(a.look), "DEC"
        rows = ledger_rows()
        if not any(r.get("look") == k and r.get("event") == "istar" for r in rows):
            ledger_append({"look": k, "event": "istar", "istar": ISTAR, "ref": "explain/AMENDMENTS.md FC-ISTAR-1",
                           "h": h_look(k), "stream": stream, "code_commit": head(), "utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())})
            log(f"ledger: look {k} I* = {ISTAR} recorded before the draw")
        assert [r["istar"] for r in ledger_rows() if r.get("look") == k and r.get("event") == "istar"] == [ISTAR]
    res: dict[str, Any] = dict(stream_kind=tag, look=k, alpha=alpha, istar=ISTAR, stream=stream, n=n, threshold="1/2",
                               go_lower=GO_LOWER, code_commit=head(), fc0=fc0_sha(), seeds={})
    for s in a.seeds:
        X = docs(s, stream, n)
        pos = positions(k if k else 1, s, n) if tag == "DEC" else \
            np.random.default_rng(12345 + s).choice(clean_set(s), size=n)        # diag: any fixed rng (not h_k)
        sha = sample_sha(k, s, stream, ISTAR, X, pos)
        if tag == "DEC":
            prev = [r for r in ledger_rows() if r.get("look") == k and r.get("seed") == s and r.get("event") == "draw"]
            if a.reeval:
                assert prev and prev[0]["sample_sha256"] == sha, "re-evaluation needs the identical, already-ledgered sample"
                ledger_append({"look": k, "seed": s, "event": "reeval", "amendment": a.reeval, "sample_sha256": sha, "code_commit": head(),
                               "utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())})
                log(f"seed {s}: re-evaluation under {a.reeval} of the ledgered sample")
            elif prev:
                assert prev[0]["sample_sha256"] == sha, "a different sample is already in the ledger for this look and seed"
                ledger_append({"look": k, "seed": s, "event": "rerun", "sample_sha256": sha, "code_commit": head(),
                               "utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())})
                log(f"seed {s}: identical sample already in the ledger: rerun logged")
            else:
                ledger_append({"look": k, "seed": s, "event": "draw", "istar": ISTAR, "n": n, "stream": stream,
                               "sample_sha256": sha, "code_commit": head(), "utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())})
                log(f"seed {s}: sample drawn and appended to the ledger (sha256 {sha[:16]}...) before any E")
        r = evaluate(s, X, pos, a.jobs, log)
        r["sample_sha256"] = sha
        r["cp_lower"] = cp_lower(r["covered"], n, alpha)
        res["seeds"][str(s)] = r
        log(f"seed {s}: coverage {r['coverage']:.4f} ({r['covered']}/{n}), CP lower {r['cp_lower']:.4f} (alpha {alpha}), "
            f"violations {r['violations']}, fallback {r['fallback_rate']:.4f}")
    design = [str(s) for s in (0, 1) if str(s) in res["seeds"]]
    if len(design) == 2:
        res["GO"] = all(res["seeds"][s]["cp_lower"] > GO_LOWER for s in design)
    dst = (ROOT / f"results/fc-look{k}-s{''.join(map(str, a.seeds))}{'-' + a.reeval if a.reeval else ''}.json") if tag == "DEC" else \
        (ROOT / f"results/explain/fc-look-diag-n{n}-s{''.join(map(str, a.seeds))}.json")
    dst.write_text(json.dumps(res, indent=1))
    log(f"wrote {dst.relative_to(ROOT)}" + (f"; GO = {res['GO']}" if "GO" in res else ""))


if __name__ == "__main__":
    main()
