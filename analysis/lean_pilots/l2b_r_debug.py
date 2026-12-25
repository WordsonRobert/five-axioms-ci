import inspect, json, textwrap, numpy as np
from x_l2_common import *
from fiveax.explain import l2b_twin as lt
src = inspect.getsource(lt.build_r).replace("    zero = IV(np.zeros((na, na), I64), np.zeros((na, na), I64))\n", "    return locals()\n")
ns = dict(vars(lt)); exec(src, ns); C = load(0); T = C.T
lam30 = np.ceil(np.array(json.load(open(XR / "a8-cert.json"))["lam"]) * 2 ** 30 + 2 ** 30 * 1e-6).astype(np.int64)
L = ns["build_r"](C.w, lam30, T, 56); S = 2.0**20
for k in ["pkn", "Llo", "rs_hi", "cmax", "rho", "wQn", "lam", "maxd", "Sup"]:
    v = np.asarray(L[k]) / S; print(k, np.quantile(v, [0, .1, .5, .9, 1]).round(4))
print("Anorm", L["Anorm"] / S, "fro", L["fro"] / S, "hold", L["hold"] / S, "good", L["good"].mean())
pf = L["pf"]; print("sbar_hi", np.quantile(pf["sbar_hi"] / S, [0, .5, 1]), "old Llo", np.quantile(pf["Llo"] / S, [0, .1, .5, 1]))
