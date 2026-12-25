"""A10 D4 (LN variance), D5 (projection vs norm bound on score change), D6 (LN-scale freeze), PREREG_L2. usage: x_l2_d456.py SEED {d4|d5|d6}"""
import json, sys
import numpy as np
from x_l2_common import *

seed, which = int(sys.argv[1]), sys.argv[2]; C = load(seed); T, K, w, R = C.T, C.K, C.w, C.R
adv = json.load(open(XR / f"l2-adv-s{seed}.json")); XA = np.array(adv["contexts"]); PA = np.array(adv["positions"])
XR_ = universe.corpus(C.u, 10_000, stream=8)[0][:, :T]; out = dict(seed=seed)
hist = lambda v: np.histogram(v, bins=[0, .25, .5, .75, 1, 1.5, 2, 3, 5, 1e9])[0].tolist()
if which == "d4":
    sig_atom = lnz(R.R1, *w.ln[1])[1]
    FR = batched(lambda xb: fwd(C, xb), XR_, 500); FA = fwd(C, XA)
    out |= dict(bins=[0, .25, .5, .75, 1, 1.5, 2, 3, 5, "inf"],
                rand=dict(s2_keys=hist(FR["s2"].ravel()), s2_queries=hist(FR["s2"][:, C.clean].ravel()), sf_queries=hist(FR["sf"][:, C.clean].ravel())),
                adv=dict(s2_keys=hist(FA["s2"].ravel()), s2_queries=hist(FA["s2"][np.arange(len(XA)), PA]), sf_queries=hist(FA["sf"][np.arange(len(XA)), PA])),
                atom_sig_lt_0_5_frac=float((sig_atom[:, :, 1:] < 0.5).mean()),
                atoms_sig_lt_0_5=[[int(a), int(b), int(j), float(sig_atom[a, b, j])] for a, b, j in zip(*np.nonzero(sig_atom < 0.5)) if j >= 1],
                atom_sig_quantiles=np.quantile(sig_atom[:, :, 1:], [0, .05, .5, .95, 1]).tolist())
    out["atoms_sig_lt_0_5"] = out["atoms_sig_lt_0_5"][:5000]
elif which == "d5":
    h0 = w.E[:, None] + w.P[None, :T]; v1 = lnz(h0, *w.ln[0])[0] @ (w.Wv[0] @ w.Wo[0])          # [t, k, d]
    g2, b2 = w.ln[1]; qM = R.q_tok[:, None] + R.q_pos[None, :T]                                    # [b_q, i, d]
    ratios, An, Bn = [], [], []
    for j in range(1, T):
        others = [k for k in range(j + 1) if k != j - 1]
        for a in range(K):
            D = (v1[:, others] - v1[a, j - 1]).reshape(-1, 64)                                    # vertex directions (before lambda)
            for b in range(K):
                lam = C.lam[a, b, j]; Vx = lam * D; kap = R.R1[a, b, j]
                Pk = kap - kap.mean(); PV = Vx - Vx.mean(-1, keepdims=True)
                s0 = np.sqrt(Pk @ Pk / 64 + 1e-5); rho = np.sqrt((Vx ** 2).sum(-1)).max(); prho = np.sqrt((PV ** 2).sum(-1)).max()
                u = qM[:, [j, max(j, min(56, T - 1))]].reshape(-1, 64) @ w.Wk[1].T                 # read-off queries -> key functionals
                gu = u * g2[None]
                # (a) norm chain: ||ln0(k+r) - ln0(k)|| <= 2 rho/(s0 - rho/8)
                na = np.where(s0 > rho / 8, np.linalg.norm(gu, axis=1) * 2 * rho / max(s0 - rho / 8, 1e-12), np.inf)
                # (b) linear-fractional: N affine (max/min at vertices incl. 0); denominator in [s_lo, s_hi]
                N0 = gu @ Pk; NV = N0[:, None] + gu @ PV.T; Nmax = np.maximum(N0, NV.max(1)); Nmin = np.minimum(N0, NV.min(1))
                s_lo = np.sqrt(max(0.0, np.sqrt(Pk @ Pk) - prho) ** 2 / 64 + 1e-5)
                s_hi = max(s0, np.sqrt(((Pk[None] + PV) ** 2).sum(-1) / 64 + 1e-5).max())
                fmax = np.where(Nmax > 0, Nmax / s_lo, Nmax / s_hi); fmin = np.where(Nmin < 0, Nmin / s_lo, Nmin / s_hi); f0 = N0 / s0
                nb = np.maximum(fmax - f0, f0 - fmin)
                An.append(na.max()); Bn.append(nb.max()); ratios.append(na.max() / nb.max() if nb.max() > 0 else np.inf)
    ratios = np.array(ratios); An = np.array(An); Bn = np.array(Bn)
    out |= dict(n_atoms=len(ratios), median_ratio=float(np.quantile(ratios, .5, method="lower")), frac_norm_vacuous=float(np.isinf(An).mean()),
                ratio_quantiles=np.quantile(ratios, [.1, .25, .5, .75, .9], method="lower").tolist(), normchain_quantiles=np.quantile(An, [.1, .5, .9], method="lower").tolist(),
                linfrac_quantiles=np.quantile(Bn, [.1, .5, .9], method="lower").tolist(), H_A2_looseness=bool(np.quantile(ratios, .5, method="lower") >= 3))
else:
    FR = batched(lambda xb: fwd(C, xb), XR_, 500); m2 = FR["s2"].mean(0); mf = FR["sf"].mean(0)
    MR = batched(lambda xb: mparts(C, xb)["logits"], XR_, 500); MA = mparts(C, XA)["logits"]
    base_r = eps(FR["logits"], MR)[:, C.clean].mean(); base_a = eps(fwd(C, XA)["logits"], MA)[np.arange(len(XA)), PA].mean()
    for nm, kw in (("freeze_LN2", dict(freeze2=m2)), ("freeze_LNf", dict(freezef=mf))):
        r_ = eps(batched(lambda xb: fwd(C, xb, **kw)["logits"], XR_, 500), MR)[:, C.clean].mean()
        a_ = eps(fwd(C, XA, **kw)["logits"], MA)[np.arange(len(XA)), PA].mean()
        out[nm] = dict(rand=float(r_), adv=float(a_), rand_change=float(r_ / base_r - 1), adv_change=float(a_ / base_a - 1))
    out |= dict(base_rand=float(base_r), base_adv=float(base_a))
    out["H_A2_real"] = bool(out["freeze_LN2"]["adv_change"] <= -0.5 and abs(out["freeze_LN2"]["rand_change"]) <= 0.2)
json.dump(out, open(XR / f"l2-{which}-s{seed}.json", "w"), indent=1)
print(json.dumps({k: v for k, v in out.items() if k not in ("atoms_sig_lt_0_5",)})[:1500])
