"""FC3: description lengths (FC_PREREG §3) and the ladder Pareto inputs. DL counts each stored rational at its numerator + denominator
bit lengths (float64 values are exact dyadics). usage: fc3_dl.py SEED NDOCS -> results/explain/fc3-dl-s{SEED}.json"""
import inspect, json, sys, time
import numpy as np
NDOC = int(sys.argv[2])
sys.argv = [sys.argv[0], sys.argv[1], "1", "M2"]
exec(open("fc2_m2.py").read().split("X = universe.corpus")[0])
from fiveax.fc import twin_iv as ti, dsl, dsl_tables as dt, iv
import fiveax.fc.iv as ivmod
from fiveax.explain import mech_ln
import x_l2_common


def bits(a):
    a = np.asarray(a, np.float64).ravel(); b = 0
    for v in a.tolist():
        n, q = float(v).as_integer_ratio(); b += max(abs(n).bit_length(), 1) + q.bit_length()
    return b


def acc(arrs):
    return dict(entries=int(sum(np.asarray(a).size for a in arrs)), bits=int(sum(bits(a) for a in arrs)))


src_bits = lambda *objs: 8 * sum(len(inspect.getsource(o).encode()) for o in objs)
t0 = time.time()
tbv = ti.Tables(w, R, T, qM, Er, al, be, sA, pV, sV, qV, U1_, S1_, np.linalg.svd(M1v)[2][:16].T, s17, sV17, S1_[16], r, Vproj if ER_RANK else None)
tb = dt.build(tbv, sV, sA)
# --- DL(E): evaluation tables (point values; one radius per table) + scalars + evaluator source
tabs = {k: v["p"] for k, v in tb.items() if k != "s"}
scal = [np.asarray(v.mid() if isinstance(v, iv.I) else v) for v in tb["s"].values()] + [np.array([v["r"] for k, v in tb.items() if k != "s"])]
per_tab = {k: acc([v]) for k, v in tabs.items()}
E_tab = acc(list(tabs.values())); E_sc = acc(scal)
ev_src = src_bits(dsl); ev_src_full = ev_src + src_bits(ivmod) + src_bits(ti.vertex_up, ti.lp_up)
E_M3_tab = acc([v for k, v in tabs.items() if k != "nEt2"])
# --- DL(weights) and mechanisms (stored rationals each mechanism reads)
L1 = [w.E, w.P[:T], *w.ln[0], w.Wq[0], w.Wk[0], w.Wv[0], w.Wo[0]]
L2common = [*w.ln[1], w.Wk[1], w.Wv[1], w.Wo[1], *w.ln[2], w.U]
Wall = [w.E, w.P, *w.ln[0], *w.ln[1], *w.ln[2], w.Wq[0], w.Wk[0], w.Wv[0], w.Wo[0], w.Wq[1], w.Wk[1], w.Wv[1], w.Wo[1], w.U]
fac = (U_[:, :16] * S_[:16], V_[:16])                                          # rank-16 E_str factors (stored as float64)
DLw = acc(Wall)
DLm = {"M": acc([R.R1[:, :, :T], R.K2[:, :, :T], R.Vt[:, :, :T], R.q_tok, R.q_pos[:T], *w.ln[2], w.U]),
       "M2": acc(L1 + L2common + [R.q_tok, R.q_pos[:T], *fac]),
       "M3": acc(L1 + L2common + [R.Q2[:, :, :T]])}
if ER_RANK:                                   # FC-A3: all weights (q_tok, q_pos, Er computed by rule) + the stored 64 x r projection
    DLm["M2rule"] = acc(Wall + [Vproj]); DLm["M2rule_projection_only"] = acc([Vproj])
fwd_src = src_bits(x_l2_common.fwd, x_l2_common.lnz)
# --- per-I* statistics on stream 8 (float twin; DECISION statistics use the rational twin, FC-A2)
X = universe.corpus(C.u, NDOC, stream=8)[0][:, :T]
late = np.array(C.late)
stats = {}
for rung in ("M2", "M3"):
    Es = []
    for s in range(0, NDOC, 100):
        Es.append(run(X[s:s + 100], rung)[0])
    E = np.concatenate(Es)
    for Ist in (30, 56):
        c = np.zeros(T, bool); c[1:Ist + 1] = True; c[late[late < T]] = False; e = E[:, c].ravel(); f = np.isfinite(e)
        stats[f"{rung}_I{Ist}"] = dict(n_pairs=int(e.size), coverage_05=float((e <= 0.5).mean()), coverage_075=float((e <= 0.75).mean()),
                                        median_E=float(np.median(e)), mean_E_finite=float(e[f].mean()), frac_inf=float(1 - f.mean()),
                                        mean_E_cap2=float(np.minimum(e, 2.0).mean()))
out = dict(seed=seed, ndocs=NDOC, stream=8,
           DL_E=dict(tables=E_tab, scalars=E_sc, per_table=per_tab, evaluator_src_bits=ev_src, evaluator_src_bits_with_iv=ev_src_full,
                     total_bits=E_tab["bits"] + E_sc["bits"] + ev_src, total_bits_with_iv=E_tab["bits"] + E_sc["bits"] + ev_src_full),
           DL_E_M3_tables=E_M3_tab, table_cap=4032 * 64, ops_pair_worst=dsl.ops_pair(T - 1)["total"], ops_cap=64 * T * T,
           DL_weights=DLw, n_params=int(sum(np.asarray(a).size for a in Wall)), DL_mech=DLm, DL_forward_src_bits=fwd_src, stats=stats,
           seconds=time.time() - t0)
json.dump(out, open(XR / f"fc3-dl-s{seed}{f'-r{ER_RANK}' if ER_RANK else ''}.json", "w"), indent=1)
print(json.dumps({k: v for k, v in out.items() if k != "DL_E"}, indent=1)); print(json.dumps(out["DL_E"]["tables"]), out["DL_E"]["total_bits"])
