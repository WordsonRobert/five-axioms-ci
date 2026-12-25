"""FC2 soundness stress: hill climb over contexts maximising err/E (and err - E) for a rung, seeded with the A10/FC1 adversarial sets.
usage: fc2_adv.py SEED RUNG  -> results/explain/fc2-adv-{RUNG}-s{SEED}.json"""
import json, sys
import numpy as np
sys.argv = [sys.argv[0], sys.argv[1], "1", sys.argv[2]]
exec(open("fc2_m2.py").read().split("X = universe.corpus")[0])
rung = RUNGS[0]


def obj(xb):
    out = []
    for s in range(0, len(xb), 100):
        E, err, _ = run(xb[s:s + 100], rung); rr = np.where(cm[None] & np.isfinite(E), err / np.maximum(E, 1e-12), -1); out.append(rr.max(-1))
    return np.concatenate(out)


g = np.random.default_rng(29); adv0 = np.array(json.load(open(XR / f"l2-adv-s{seed}.json"))["contexts"])[:, :T]
Rn, B, rounds = 60, 20, 25
cur = np.concatenate([adv0[:30], g.integers(0, K, (Rn - 30, T))]); val = obj(cur)
for _ in range(rounds):
    prop = np.repeat(cur, B, 0); idx = g.integers(0, T, len(prop)); prop[np.arange(len(prop)), idx] = g.integers(0, K, len(prop))
    pv_ = obj(prop).reshape(Rn, B); j = pv_.argmax(1); best = pv_[np.arange(Rn), j]; imp = best >= val
    cur[imp] = prop.reshape(Rn, B, T)[np.arange(Rn), j][imp]; val = np.where(imp, best, val)
res = dict(seed=seed, rung=rung, max_err_over_E=float(val.max()), median=float(np.median(val)), violations=int((val > 1 + 1e-9).sum()), climbs=Rn, rounds=rounds)
json.dump(res, open(XR / f"fc2-adv-{rung}-s{seed}.json", "w"), indent=1); print(res)
