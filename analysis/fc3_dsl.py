"""FC3: the DSL evaluator of FC-DEF-E (fiveax/fc/dsl.py, no length-64 op of E's own) against the FC2 interval twin, on diagnostics
stream 8. usage: fc3_dsl.py SEED NCTX -> results/explain/fc3-dsl-s{SEED}.json"""
import json, sys, time
import numpy as np
NCTX = int(sys.argv[2])
sys.argv = [sys.argv[0], sys.argv[1], "1", "M2"]
exec(open("fc2_m2.py").read().split("X = universe.corpus")[0])
from fiveax.fc import twin_iv as ti, dsl, dsl_tables as dt
t0 = time.time()
tbv = ti.Tables(w, R, T, qM, Er, al, be, sA, pV, sV, qV, U1_, S1_, np.linalg.svd(M1v)[2][:16].T, s17, sV17, S1_[16], r, Vproj if ER_RANK else None)
tb = dt.build(tbv, sV, sA)
radii = {k: v["r"] for k, v in tb.items() if k != "s"}
print("tables", round(time.time() - t0), "s; certified", tbv.certified, flush=True)
X = universe.corpus(C.u, NCTX, stream=8)[0][:, :T]
Ed, Ei, errs = [], [], []
for s in range(0, NCTX, 16):
    x = X[s:s + 16]
    mi, err = dt.mech_iv(x, tbv, C, "M2"); Ed.append(dsl.E_dsl(x, tb, mi).hi); errs.append(err.lo)
    Ei.append(ti.E_iv(x, tbv, C, "M2", cm)[0].hi)
Ed, Ei, el = np.concatenate(Ed), np.concatenate(Ei), np.concatenate(errs)
sel = np.broadcast_to(cm[None], Ed.shape)
fin = sel & np.isfinite(Ed) & np.isfinite(Ei)
rel = np.abs(Ed[fin] - Ei[fin]) / np.maximum(Ei[fin], 0.5)
ops = dsl.ops_pair(T - 1)
out = dict(seed=seed, nctx=NCTX, n_pairs=int(sel.sum()), certified=bool(tbv.certified), violations=int((el[sel] > Ed[sel]).sum()),
           finite_mismatch=int((np.isfinite(Ed) != np.isfinite(Ei))[sel].sum()), max_rel_dsl_vs_twin=float(rel.max()),
           flips_05=int(((Ed[sel] <= 0.5) != (Ei[sel] <= 0.5)).sum()), flips_075=int(((Ed[sel] <= 0.75) != (Ei[sel] <= 0.75)).sum()),
           coverage_05_dsl=float((Ed[sel] <= 0.5).mean()), coverage_05_twin=float((Ei[sel] <= 0.5).mean()),
           max_table_radius=max(radii.values()), ops_pair_worst=ops, ops_cap=64 * T * T, seconds=time.time() - t0)
json.dump(out, open(XR / f"fc3-dsl-s{seed}{f'-r{ER_RANK}' if ER_RANK else ''}.json", "w"), indent=1); print(json.dumps(out, indent=1))
