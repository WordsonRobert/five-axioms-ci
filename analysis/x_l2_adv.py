"""A10 adversarial set (PREREG_L2): E5-style hill climbing on the max clean-position error; top-100 distinct contexts. usage: x_l2_adv.py SEED"""
import json, sys, time
import numpy as np
from x_l2_common import *

seed = int(sys.argv[1]); C = load(seed); T, K = C.T, C.K


def err(x):
    return batched(lambda xb: eps(fwd(C, xb)["logits"], mparts(C, xb)["logits"]), x, 1000)


def obj(x):
    e = err(x); return np.where(C.clean[None], e, -1).max(-1)


t0 = time.time(); rng = np.random.default_rng(11); Rn, B, rounds = 200, 50, 40
cur = rng.integers(0, K, (Rn, T))
e5 = json.load(open(XR / f"e5-a0-s{seed}.json"))["cells"]
starts = [v["worst_context"][:T] for v in e5.values() if v.get("worst_context")]
cur[:len(starts)] = np.array(starts)
val = obj(cur)
for r in range(rounds):
    prop = np.repeat(cur, B, 0); idx = rng.integers(0, T, len(prop)); prop[np.arange(len(prop)), idx] = rng.integers(0, K, len(prop))
    pv = obj(prop).reshape(Rn, B); j = pv.argmax(1); best = pv[np.arange(Rn), j]; imp = best >= val
    cur[imp] = prop.reshape(Rn, B, T)[np.arange(Rn), j][imp]; val = np.where(imp, best, val)
    if r % 10 == 9:
        print(r, round(float(val.max()), 3), round(float(np.median(val)), 3), f"{time.time() - t0:.0f}s", flush=True)
order = np.argsort(-val); seen = set(); keep = []
for o in order:
    t = tuple(cur[o])
    if t not in seen:
        seen.add(t); keep.append(o)
    if len(keep) == 100:
        break
X = cur[keep]; e = err(X); pos = np.where(C.clean[None], e, -1).argmax(-1)
json.dump(dict(seed=seed, contexts=X.tolist(), positions=pos.tolist(), err=e[np.arange(len(X)), pos].tolist(), n_distinct=len(keep),
               seconds=time.time() - t0), open(XR / f"l2-adv-s{seed}.json", "w"))
print("seed", seed, "adv max", e[np.arange(len(X)), pos].max(), "min of top100", e[np.arange(len(X)), pos].min(), f"{time.time() - t0:.0f}s")
