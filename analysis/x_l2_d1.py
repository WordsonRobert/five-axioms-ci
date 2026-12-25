"""A10 D1 (PREREG_L2): adversarial-context anatomy and binary-feature clustering. usage: x_l2_d1.py SEED"""
import json, sys
import numpy as np
from x_l2_common import *

seed = int(sys.argv[1]); C = load(seed); T, K = C.T, C.K
sig_atom = lnz(C.R.R1, *C.w.ln[1])[1]                       # exact LN2 sigma of the atoms [a, b, j]
adv = json.load(open(XR / f"l2-adv-s{seed}.json")); XA = np.array(adv["contexts"]); PA = np.array(adv["positions"])
XR_ = universe.corpus(C.u, 10_000, stream=8)[0][:, :T]


def feats(x, F, M, pos=None):
    """Per (context, position) records; pos=None -> all clean positions."""
    n = len(x); mt = matched(x); pv = np.concatenate([x[:, :1], x[:, :-1]], 1); jj = np.arange(T)
    lamk = C.lam[pv, x, jj]; lamk[:, 0] = 0.0                  # lambda of the triple at each position (0 at j = 0)
    sigk = sig_atom[pv, x, jj]
    e = eps(F["logits"], M["logits"])
    if pos is None:
        nn, ii = np.nonzero(np.broadcast_to(C.clean[None], (n, T)))
    else:
        nn, ii = np.arange(n), pos
    m_ = mt[nn, ii]                                          # [P, T]
    N = m_.sum(-1)
    mlam = np.where(m_, lamk[nn], 0).max(-1)
    msig = np.where(m_, sigk[nn], np.inf).min(-1)
    msig_net = np.where(m_, F["s2"][nn], np.inf).min(-1)
    foll = np.array([len(set(x[a][m_[k]].tolist())) for k, a in enumerate(nn)])
    a2 = F["a2"][nn, ii]; sink = a2[:, 0]
    nonm = np.where(m_ | (np.arange(T)[None] == 0) | (np.arange(T)[None] > ii[:, None]), -1, a2)
    top5 = np.sort(nonm, -1)[:, -5:].clip(0).sum(-1)
    return dict(err=e[nn, ii], i=ii, N=N, followers=foll, max_matched_lam=mlam, query_lam=lamk[nn, ii], min_matched_sig_atom=msig,
                min_matched_sig_net=msig_net, sig2_i=F["s2"][nn, ii], sigf_i=F["sf"][nn, ii], sink=sink, top5_nonmatched=top5)


FR = batched(lambda xb: fwd(C, xb), XR_, 500); MR = batched(lambda xb: mparts(C, xb), XR_, 500)
r = feats(XR_, FR, MR)
FA = fwd(C, XA); MA = mparts(C, XA); a = feats(XA, FA, MA, PA)
p5 = float(np.quantile(r["sigf_i"], 0.05))


def binf(d):
    return {"f1_matched_lam_gt_0.2": d["max_matched_lam"] > 0.2, "f2_query_lam_gt_0.2": d["query_lam"] > 0.2,
            "f3_min_matched_sig_lt_0.5": d["min_matched_sig_atom"] < 0.5, "f4_sink_gt_0.5": d["sink"] > 0.5, "f5_followers_ge_3": d["followers"] >= 3,
            "f6_N_le_1": d["N"] <= 1, "f7_i_ge_50": d["i"] >= 50, "f8_sigf_lt_rand_p5": d["sigf_i"] < p5}


BA, BR = binf(a), binf(r); out = dict(seed=seed, sigf_rand_p5=p5, n_adv=len(XA), n_rand_pairs=int(len(r["err"])), features={})
for k in BA:
    fa, fr = float(BA[k].mean()), float(BR[k].mean())
    out["features"][k] = dict(adv=fa, rand=fr, lift=fa / fr if fr > 0 else float("inf"), selected=bool(fa > 0.7 and (fr == 0 or fa / fr >= 2)))
out["H_A1_real"] = bool(out["features"]["f1_matched_lam_gt_0.2"]["adv"] >= 0.7 and out["features"]["f1_matched_lam_gt_0.2"]["lift"] >= 2)
out["H_A5_real"] = float(((a["sink"] > 0.5) & (a["N"] <= 1)).mean()) >= 0.7
out["H_A5_frac"] = float(((a["sink"] > 0.5) & (a["N"] <= 1)).mean())
summ = lambda d: {k: dict(mean=float(np.mean(v[np.isfinite(v)])) if np.isfinite(v).any() else None, median=float(np.median(v[np.isfinite(v)])) if np.isfinite(v).any() else None)
                  for k, v in d.items()}
out["adv_summary"] = summ({k: np.asarray(v, float) for k, v in a.items()}); out["rand_summary"] = summ({k: np.asarray(v, float) for k, v in r.items()})
out["adv_records"] = [{k: (float(v[t]) if np.isfinite(v[t]) else None) for k, v in a.items()} for t in range(len(XA))]
json.dump(out, open(XR / f"l2-d1-s{seed}.json", "w"), indent=1)
print("seed", seed, {k: (round(v["adv"], 2), round(v["rand"], 2), v["selected"]) for k, v in out["features"].items()}, "H-A1", out["H_A1_real"], "H-A5", round(out["H_A5_frac"], 2))
