"""FC2 gate item: float vs outward-rounded twin of E (rung M'2). usage: fc2_iv.py SEED NCTX [RUNG=M2] -> results/explain/fc2-iv-{RUNG}-s{SEED}.json"""
import json, sys, time
import numpy as np
NCTX = int(sys.argv[2]); RG = sys.argv[3] if len(sys.argv) > 3 else "M2"
sys.argv = [sys.argv[0], sys.argv[1], "1", RG]
exec(open("fc2_m2.py").read().split("X = universe.corpus")[0])
from fiveax.fc import twin_iv as ti
t0 = time.time()
tb = ti.Tables(w, R, T, qM, Er, al, be, sA, pV, sV, qV, U1_, S1_, np.linalg.svd(M1v)[2][:16].T, s17, sV17, S1_[16], r, Vproj if ER_RANK else None)
print("tables", round(time.time() - t0), "s; certified", tb.certified, tb.cert_A, tb.cert_V, tb.cert_1, tb.cert_orth, flush=True)
X = universe.corpus(C.u, NCTX, stream=8)[0][:, :T]
Ef, errf, _ = run(X, RG)
Ei, erri, ok = ti.E_iv(X, tb, C, RG, cm)
sel = np.broadcast_to(cm[None], Ef.shape) & np.isfinite(Ef) & np.isfinite(Ei.hi)
rel = np.abs(Ef[sel] - Ei.hi[sel]) / np.maximum(Ei.hi[sel], 1e-300)
out = dict(seed=seed, rung=RG, nctx=NCTX, certified=tb.certified, n_pairs=int(sel.sum()),
           finite_mismatch=int((np.isfinite(Ef) != np.isfinite(Ei.hi))[np.broadcast_to(cm[None], Ef.shape)].sum()),
           max_rel_float_vs_iv=float(rel.max()), max_diff_over_max_E_eps=float((np.abs(Ef[sel] - Ei.hi[sel]) / np.maximum(Ei.hi[sel], 0.5)).max()), precision=str(np.finfo(ti.iv.DT).dtype), agree_le1=float((np.abs(Ef[sel] - Ei.hi[sel]) / np.maximum(Ei.hi[sel], 0.5))[Ei.hi[sel] <= 1.0].max()), n_le1=int((Ei.hi[sel] <= 1.0).sum()), decision_flips_05=int(((Ef[sel] <= 0.5) != (Ei.hi[sel] <= 0.5)).sum()), decision_flips_075=int(((Ef[sel] <= 0.75) != (Ei.hi[sel] <= 0.75)).sum()), median_rel=float(np.median(rel)), float_above_iv_upper=int((Ef[sel] > Ei.hi[sel]).sum()),
           violations_iv=int((erri.lo[sel] > Ei.hi[sel]).sum()), err_float_in_iv=bool(((errf[sel] >= erri.lo[sel] - 1e-15) & (errf[sel] <= erri.hi[sel] + 1e-15)).all()),
           max_E_width_rel=float((Ei.width()[sel] / Ei.hi[sel]).max()), coverage_05_iv=float((Ei.hi[sel] <= 0.5).mean()), seconds=time.time() - t0)
json.dump(out, open(XR / f"fc2-iv-{RG}-s{seed}{f'-r{ER_RANK}' if ER_RANK else ''}.json", "w"), indent=1); print(json.dumps(out, indent=1))
