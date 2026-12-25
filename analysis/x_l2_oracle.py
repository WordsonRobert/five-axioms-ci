"""A10 L2-C oracle (diagnostic stream 8, not the decision stream 7): per L2 phi-cell observed max error = lower bound on any sound eps-hat.
Also the share of clean pairs in stratum S-clean (A10.1 item 3, planning estimate). usage: x_l2_oracle.py SEED [NDOCS]"""
import json, sys
import numpy as np
from x_l2_common import *
from fiveax.explain import eps_cell as ec

seed = int(sys.argv[1]); ND = int(sys.argv[2]) if len(sys.argv) > 2 else 10_000; STREAM = int(sys.argv[3]) if len(sys.argv) > 3 else 8; C = load(seed); T = C.T
sig_atom = lnz(C.R.R1, *C.w.ln[1])[1]
X = universe.corpus(C.u, ND, stream=STREAM)[0][:, :T]
cells = {}; n_clean = 0; n_sclean = 0; adv_cells = {}
def cellkeys(x, e):
    mt = matched(x); pv = np.concatenate([x[:, :1], x[:, :-1]], 1); jj = np.arange(T)
    lamk = C.lam[pv, x, jj]; lamk[:, 0] = 0; sigk = sig_atom[pv, x, jj]
    N = mt.sum(-1); mlam = np.where(mt, lamk[:, None, :], 0).max(-1); msig = np.where(mt, sigk[:, None, :], np.inf).min(-1)
    rg = ec.regime_idx(N); bm = np.where(N == 0, 0, ec.bucket_idx(mlam) + 1); bq = ec.bucket_idx(lamk)
    bs = np.select([N == 0, msig < 0.5, msig < 1.0], [3, 0, 1], 2)
    cl = np.broadcast_to(~C.clean[None], x.shape).astype(int)
    return rg, cl, bm, bq, bs, mlam, N
tot = {}
for s0 in range(0, ND, 500):
    x = X[s0:s0 + 500]; e = eps(fwd(C, x)["logits"], mparts(C, x)["logits"])
    rg, cl, bm, bq, bs, mlam, N = cellkeys(x, e)
    key = (((rg * 2 + cl) * 6 + bm) * 5 + bq) * 4 + bs
    m = cl == 0
    for k_, ev in zip(key[m], e[m]):
        pass
    kk = key[m]; ee = e[m]
    order = np.argsort(kk); kk, ee = kk[order], ee[order]
    u, st = np.unique(kk, return_index=True); mx = np.maximum.reduceat(ee, st); cnt = np.diff(np.append(st, len(kk)))
    for a_, b_, c_ in zip(u, mx, cnt):
        o = tot.get(int(a_), [0.0, 0]); tot[int(a_)] = [max(o[0], float(b_)), o[1] + int(c_)]
    n_clean += int(m.sum()); n_sclean += int((m & (mlam <= 0.2)).sum())
bad = sum(c for mx, c in tot.values() if mx > 0.5)
out = dict(seed=seed, stream=STREAM, ndocs=ND, n_clean_pairs=n_clean, n_cells=len(tot), share_clean_pairs_in_cells_obsmax_gt_0_5=bad / n_clean,
           max_coverage_any_sound_table=1 - bad / n_clean, S_clean_share=n_sclean / n_clean,
           cells={str(k): v for k, v in sorted(tot.items())})
json.dump(out, open(XR / (f"l2-oracle-s{seed}.json" if STREAM == 8 else f"l2-oracle-s{seed}-stream{STREAM}.json"), "w"), indent=1)
print(json.dumps({k: v for k, v in out.items() if k != "cells"}))
