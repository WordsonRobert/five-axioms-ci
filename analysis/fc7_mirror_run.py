"""FC7 diagnostic: run the Python transliteration of the Lean evaluator `Es` (fiveax/fc/e_mirror.py) for seed 0 on the first
NDOCS documents of the diagnostics stream (8), positions 1..IMAX. Reports atomsOK, fwdOK, per-position Epos some/none (with the
failing posOK conjuncts), Es and Bfb.  usage: fc7_mirror_run.py [NDOCS=4] [IMAX=30]
-> results/explain/fc7-mirror-s0.json.  Not cross-validated against Lean kernel evaluation."""
import json
import sys
import time
from fractions import Fraction
from pathlib import Path

import yaml

from fiveax.data import universe
from fiveax.fc import e_mirror as em

ROOT = Path(__file__).resolve().parents[1]
ND = int(sys.argv[1]) if len(sys.argv) > 1 else 4
IMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 30
STREAM, P, SQD, T = 8, 64, Fraction(8), 63
t00 = time.time()


def log(msg: str) -> None:
    print(f"[{time.time() - t00:7.1f}s] {msg}", flush=True)


cfg = yaml.safe_load(open(ROOT / "explain/checkpoints/a0-s0/config.yaml"))
u = universe.UniverseConfig(**cfg["universe"])
X = universe.corpus(u, ND, stream=STREAM)[0][:, :T]
ctxs = [[int(t) for t in row] for row in X]
assert all(0 <= t < 8 for c in ctxs for t in c), "context token outside Fin 8"
log(f"contexts: {ND} documents of stream {STREAM} (universe {u})")

th, V0 = em.load_theta0()
log("theta0, V0 loaded")
D0 = em.load_D0(th, log)
log("D0 loaded")
t_at = time.time()
A = em.mkAtoms(P, th, V0, SQD, log)
t_at = time.time() - t_at
aok = em.atomsOK(A)
log(f"mkAtoms done in {t_at:.1f}s; atomsOK = {aok}")
bfb = em.Bfb(th)
log(f"Bfb = {float(bfb):.6g}")

positions = list(range(1, IMAX + 1))
out: dict[str, object] = dict(seed=0, stream=STREAM, ndocs=ND, P=P, sqd=8, positions=positions, bfb=float(bfb),
                              bfb_exact=str(bfb), atomsOK=aok, mkAtoms_seconds=t_at, contexts=[],
                              note="Python transliteration of FiveAxioms.FC.Ev.Es (fiveax/fc/e_mirror.py); "
                                   "not cross-validated against Lean kernel evaluation")
rows = []
for n, c in enumerate(ctxs):
    t0 = time.time()
    R = em.Es_ctx(P, th, A, SQD, D0, c, positions)
    dt = time.time() - t0
    log(f"context {n}: atomsOK={R.atoms_ok} fwdOK={R.fwd_ok} {R.fwd_parts} ({dt:.1f}s)")
    pos = []
    for i in positions:
        v = R.epos[i]
        failed = [k for k, ok in R.posok[i].items() if not ok]
        pos.append(dict(i=i, epos="some" if v is not None else "none", epos_value=(v / 2 ** P if v is not None else None),
                        posOK_failed=failed, Es=float(R.es[i]), Es_exact=str(R.es[i]), Es_is_Bfb=R.es[i] == R.bfb))
        print(f"  i={i:2d} Epos={'some' if v is not None else 'none'}"
              f" G={'' if v is None else f'{v / 2 ** P:.6g}':>10} Es={float(R.es[i]):.6g}"
              f"{' (=Bfb)' if R.es[i] == R.bfb else ''}{'  failed: ' + ','.join(failed) if failed else ''}")
    rows.append(dict(doc=n, tokens=c, atomsOK=R.atoms_ok, fwdOK=R.fwd_ok, fwdOK_parts=R.fwd_parts, seconds=dt, positions=pos))
    out["contexts"] = rows
    out["total_seconds"] = time.time() - t00
    dst = ROOT / "results/explain/fc7-mirror-s0.json"
    dst.write_text(json.dumps(out, indent=1))
    if n == 0 and dt > 600:
        log(f"context 0 took {dt:.0f}s > 600s: estimate for {ND} contexts {dt * ND:.0f}s; stopping")
        break
log(f"wrote results/explain/fc7-mirror-s0.json; total {time.time() - t00:.1f}s")
