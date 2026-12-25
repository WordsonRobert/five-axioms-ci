"""E5 (EXPLAIN_PREREG §5 with A4): empirical eps of the A4 mechanism M on the A0 LN model, per (regime N_c in {0,1,>=2}) x (position class).
usage: x_e5.py SEED [n_random]. Writes results/explain/e5-a0-s{SEED}.json (incl. the worst contexts found)."""
import json, sys, time
from pathlib import Path
import numpy as np, torch, yaml
from fiveax.data import universe
from fiveax.explain import mech, mech_ln
from fiveax.models.attn_only import Transformer

ROOT = Path(__file__).resolve().parents[1]; arg = sys.argv[1]; NR = int(sys.argv[2]) if len(sys.argv) > 2 else 1_000_000
if arg.isdigit():
    seed = int(arg); dd = ROOT / f"explain/checkpoints/a0-s{seed}"; tag = f"a0-s{seed}"
else:
    dd = Path(arg); tag = dd.name.split("-2026")[0]; seed = int(yaml.safe_load(open(dd / "config.yaml"))["train"]["seed"])
if not (dd / "final.pt").exists():
    dd = dd / "checkpoints"
c = yaml.safe_load(open((dd if (dd / "config.yaml").exists() else dd.parent) / "config.yaml")); u = universe.UniverseConfig(**c["universe"])
m = Transformer(u.vocab, d=c["train"]["d"], layers=2, heads=1, max_len=u.T); m.load_state_dict(torch.load(dd / "final.pt")); m.eval()
T, K = u.T - 1, u.K; R = mech_ln.readoff(m, T); w = mech_ln.weights(m)


def eps_of(x):
    out = []
    for s in range(0, len(x), 1024):
        xb = x[s:s + 1024]; net, _, _ = mech_ln.net_forward(m, xb); out.append(mech.eps(net, mech_ln.mech_logits(w, R, xb)))
    return np.concatenate(out)


X0 = universe.corpus(u, 4096, stream=6)[0][:, :T]; L0, A, _ = mech_ln.net_forward(m, X0); SCALE = float(np.abs(L0 - L0.mean(-1, keepdims=True)).max(-1).mean())
pm = np.array([1.0] + [A[0][:, i, i - 1].mean() for i in range(1, T)]); bad = np.maximum.accumulate(pm < 0.8)   # A5: causal closure
CLS = {"clean": ~bad, "late": bad}; print("late positions:", np.where(bad)[0].tolist(), flush=True)
cells = [(k, cl) for k in range(3) for cl in CLS if CLS[cl].any()]


def cellmax(x, e):
    reg = mech_ln.regime(x); return {(k, cl): np.where((reg == k) & CLS[cl][None], e, -1.0).max(-1) for k, cl in cells}


res = dict(tag=tag, logit_scale=SCALE, seed=seed, T_in=T, late_positions=np.where(bad)[0].tolist(), L1_prev_by_pos=pm.tolist(), beta=R.beta, sigma=R.sigma, cells={})
best = {cell: (-1.0, None) for cell in cells}


def update(x, src):
    cm = cellmax(x, eps_of(x))
    for cell, v in cm.items():
        i = int(v.argmax())
        if v[i] > best[cell][0]:
            best[cell] = (float(v[i]), x[i].tolist()); res["cells"].setdefault(f"{cell[0]}|{cell[1]}", {})["argmax_src"] = src
    return cm


# (i) random
t0 = time.time(); agg = {cell: [0.0, 0, -1.0] for cell in cells}; allmax = -1.0; summ = [0.0, 0]
for s in range(0, NR, 16384):
    xb = np.stack([universe.document(u, d, 6).tokens for d in range(s, min(s + 16384, NR))])[:, :T]
    e = eps_of(xb); reg = mech_ln.regime(xb); summ[0] += e.sum(); summ[1] += e.size
    for k, cl in cells:
        mk = (reg == k) & CLS[cl][None]; agg[(k, cl)][0] += e[mk].sum(); agg[(k, cl)][1] += mk.sum(); agg[(k, cl)][2] = max(agg[(k, cl)][2], e[mk].max(initial=-1))
    update(xb[np.argsort(-e.max(-1))[:64]], "random")
res["random"] = dict(n=NR, mean=summ[0] / max(summ[1], 1), seconds=time.time() - t0,
                     cells={f"{k}|{cl}": dict(mean=v[0] / max(v[1], 1), max=v[2], n=int(v[1])) for (k, cl), v in agg.items()})
print("random", json.dumps(res["random"]["cells"]), f"{time.time() - t0:.0f}s", flush=True)
# (iii) structured
st = [np.full(T, a) for a in range(K)] + [np.resize([a, b], T) for a in range(K) for b in range(K) if a != b]
st += [np.resize([a, b, cc], T) for a in range(K) for b in range(K) for cc in range(K) if len({a, b, cc}) == 3][:128]
allpairs = [a for a in range(K) for _ in range(K)]; seq = []
for a in range(K):
    for b in range(K):
        seq += [a, b]
st.append(np.resize(np.array(seq), T))
rng = np.random.default_rng(7); st += [np.where(np.arange(T) < T - 1, rng.integers(0, K - 1, T), K - 1) for _ in range(64)]   # x_last unseen earlier (N=0)
update(np.array(st), "structured")
# (ii) adversarial: hill climbing per cell, then beam
rng = np.random.default_rng(11)
for cell in cells:
    t1 = time.time(); Rn, B, rounds = 200, 50, 40
    cur = rng.integers(0, K, (Rn, T))
    cur[: min(Rn, 32)] = np.array([best[cell][1]] * min(Rn, 32)) if best[cell][1] is not None else cur[: min(Rn, 32)]
    val = cellmax(cur, eps_of(cur))[cell]
    for r in range(rounds):
        prop = np.repeat(cur, B, 0); idx = rng.integers(0, T, len(prop)); prop[np.arange(len(prop)), idx] = rng.integers(0, K, len(prop))
        pv = cellmax(prop, eps_of(prop))[cell].reshape(Rn, B); j = pv.argmax(1); imp = pv[np.arange(Rn), j] >= val
        cur[imp] = prop.reshape(Rn, B, T)[np.arange(Rn), j][imp]; val = np.where(imp, pv[np.arange(Rn), j], val)
    i = int(val.argmax())
    if val[i] > best[cell][0]:
        best[cell] = (float(val[i]), cur[i].tolist()); res["cells"].setdefault(f"{cell[0]}|{cell[1]}", {})["argmax_src"] = "hillclimb"
    # beam over prefixes (causal: eps at i depends on x_{0..i}); score = cell max so far
    beam = np.arange(K)[:, None]
    for L in range(2, T + 1):
        cand = np.concatenate([np.repeat(beam, K, 0), np.tile(np.arange(K), len(beam))[:, None]], 1)
        net, _, _ = mech_ln.net_forward(m, cand); e = mech.eps(net, mech_ln.mech_logits(w, R, cand)); reg = mech_ln.regime(cand)
        sc = np.where((reg == cell[0]) & CLS[cell[1]][None, :L], e, -1.0).max(-1) + 1e-3 * e.max(-1)
        beam = cand[np.argsort(-sc)[:64]]
    bv = cellmax(beam, eps_of(beam))[cell]; i = int(bv.argmax())
    if bv[i] > best[cell][0]:
        best[cell] = (float(bv[i]), beam[i].tolist()); res["cells"].setdefault(f"{cell[0]}|{cell[1]}", {})["argmax_src"] = "beam"
    print(cell, "hill %.3f beam %.3f best %.3f" % (val.max(), bv.max(), best[cell][0]), f"{time.time() - t1:.0f}s", flush=True)
for (k, cl), (v, x) in best.items():
    res["cells"].setdefault(f"{k}|{cl}", {}).update(adv_max=v, eps_target=2 * v, worst_context=x)
json.dump(res, open(ROOT / f"results/explain/e5-{tag}.json", "w"), indent=1)
print({k: round(v["eps_target"], 3) for k, v in res["cells"].items()})
