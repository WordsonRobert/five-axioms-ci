"""E6 (EXPLAIN_PREREG §6 with the A4 mechanism) on the A0 LN models: E_M = 1 - S(M)/S(Bayes) (S = mean squared Hellinger against the network),
count weights w(N), and the H1/H3/H2 sequential ablation (beta -> inf = attention restricted to matches with the A4 scores among them;
flat p = uniform over matches). Document bootstrap CIs. usage: x_e6.py [seeds...]"""
import json, sys
from pathlib import Path
import numpy as np, torch, yaml
from fiveax.data import bayes, universe
from fiveax.explain import mech, mech_ln
from fiveax.models.attn_only import Transformer

ROOT = Path(__file__).resolve().parents[1]; seeds = [int(s) for s in sys.argv[1:]] or [0]; out = {}


def H2(p, q):
    return 1 - np.sqrt(p * q).sum(-1)


def ablate(w, R, x, mode):
    n, T = x.shape; pv = np.concatenate([x[:, :1], x[:, :-1]], 1); jj = np.arange(T); causal = np.tril(np.ones((T, T), bool))
    s = mech_ln.scores_M(R, x); mt = (pv[:, None, :] == x[:, :, None]); mt[:, :, 0] = False; mt &= causal[None]
    if mode == "flat":
        s = np.zeros_like(s)
    s = np.where(causal, s, -np.inf)
    if mode in ("inf", "flat"):
        s = np.where(mt.any(-1, keepdims=True), np.where(mt, s, -np.inf), s)   # no match: keep M's attention
    a = np.exp(s - s.max(-1, keepdims=True)); a /= a.sum(-1, keepdims=True)
    return mech_ln.ln(R.R1[pv, x, jj] + a @ R.Vt[pv, x, jj], *w.ln[2]) @ w.U


for seed in seeds:
    dd = ROOT / f"explain/checkpoints/a0-s{seed}"; c = yaml.safe_load(open(dd / "config.yaml")); u = universe.UniverseConfig(**c["universe"])
    m = Transformer(u.vocab, d=64, layers=2, heads=1, max_len=u.T); m.load_state_dict(torch.load(dd / "final.pt")); m.eval()
    T = u.T - 1; R = mech_ln.readoff(m, T); w = mech_ln.weights(m); Q = universe.global_table(u)
    X = universe.corpus(u, 2048, stream=5)[0][:, :T]
    net = np.concatenate([mech_ln.net_forward(m, X[s:s + 512])[0] for s in range(0, len(X), 512)])
    P = {"net": mech.softmax(net), "bayes": bayes.pstar(X, Q, u.alpha)}
    for mode, nm in (("M", "M"), ("inf", "M_inf"), ("flat", "M_inf_flat")):
        P[nm] = np.concatenate([mech.softmax(ablate(w, R, X[s:s + 512], mode) if mode != "M" else mech_ln.mech_logits(w, R, X[s:s + 512])) for s in range(0, len(X), 512)])
    hd = {k: H2(P["net"], v).mean(1) for k, v in P.items() if k != "net"}      # per document
    rng = np.random.default_rng(0); B = 2000; idx = rng.integers(0, len(X), (B, len(X)))
    EM = 1 - hd["M"] / hd["bayes"].mean() if False else None
    em_pt = 1 - hd["M"].mean() / hd["bayes"].mean(); em_bs = 1 - hd["M"][idx].mean(1) / hd["bayes"][idx].mean(1)
    bins = [(1, 4), (5, 9), (10, 10_000)]
    W = {k: mech.count_weight(P[k], X, Q, u.alpha, bins) for k in ("net", "M", "M_inf", "M_inf_flat")}
    wb = {b["lo"]: b["w_bayes"] for b in W["net"]}
    dec = {}
    for i, b in enumerate(bins):
        wn, wM, wI, wF = (W[k][i]["w"] for k in ("net", "M", "M_inf", "M_inf_flat")); lo = b[0]
        dec[lo] = dict(w_net=wn, w_M=wM, w_bayes=wb[lo], gap_net=wn - wb[lo], gap_M=wM - wb[lo], H1=wM - wI, H3=wI - wF, H2=wF - wb[lo])
    out[f"a0-s{seed}"] = dict(E_M=em_pt, E_M_ci=[float(np.quantile(em_bs, .025)), float(np.quantile(em_bs, .975))],
                              S_M=float(hd["M"].mean()), S_bayes=float(hd["bayes"].mean()), S_M_inf=float(hd["M_inf"].mean()),
                              S_M_inf_flat=float(hd["M_inf_flat"].mean()), decomposition=dec)
    print(seed, f"E_M {em_pt:.3f} ({np.quantile(em_bs, .025):.3f}, {np.quantile(em_bs, .975):.3f})  S(M) {hd['M'].mean():.5f} S(Bayes) {hd['bayes'].mean():.5f}")
    for lo, dv in dec.items():
        print("   N>=%d" % lo, {k: round(v, 3) for k, v in dv.items()})
json.dump(out, open(ROOT / "results/explain/e6-a0.json", "w"), indent=1)
