"""E-E: Wurgaft et al. (arXiv:2506.17859v2) hierarchical Bayesian baseline, reimplemented for A0. Choices and citations: state/DECISIONS.md (E-E).
usage: e_e.py   -> results/calibration/e_e.json
"""
import bz2, inspect, json, lzma
import brotli, numpy as np, torch, yaml, zstandard
from scipy.optimize import minimize
from r3_common import bayes_for, preds, runs
from fiveax import stats
from fiveax.data import universe

EPS = 1e-12


def tasks(u: universe.UniverseConfig, stream: int) -> np.ndarray:
    return np.stack([universe.document(u, d, stream).P for d in range(u.n_docs)])


def memorizing(E: np.ndarray, P: np.ndarray, chunk: int = 64) -> np.ndarray:
    """Eq. 1 / App. G.1 (bigram form): p(next | x_{0..t}) = sum_d w_d(t) P_d(x_t, .), w_d(t) ∝ prod_{i<t} P_d(x_i, x_{i+1})."""
    lP = torch.tensor(np.log(P), dtype=torch.float64); Pt = torch.tensor(P, dtype=torch.float64); K = P.shape[1]; out = []
    for s in range(0, len(E), chunk):
        x = torch.tensor(E[s:s + chunk]); n, T = x.shape
        ll = lP[:, x[:, :-1], x[:, 1:]]                                   # [D, n, T-1]
        ll = torch.cat([torch.zeros(lP.shape[0], n, 1, dtype=ll.dtype), ll.cumsum(-1)], -1)   # [D, n, T]
        w = torch.softmax(ll, 0).reshape(lP.shape[0], n * T)
        xf = x.reshape(-1); o = torch.empty(n * T, K, dtype=torch.float64)
        for a in range(K):
            m = xf == a
            o[m] = w[:, m].T @ Pt[:, a, :]
        out.append(o.reshape(n, T, K).numpy())
    return np.concatenate(out)


def mom(v: np.ndarray, blocks: int = 16) -> float:
    return float(np.median([b.mean() for b in np.array_split(v, blocks)]))


def nll(p: np.ndarray, X: np.ndarray) -> np.ndarray:
    return -np.log(np.take_along_axis(p[:, :-1], X[:, 1:, None], -1)[..., 0] + EPS).ravel()


def ksize(src: str, arrays: list[np.ndarray]) -> float:
    lines = [l for l in src.splitlines() if l.strip() and not l.strip().startswith("#") and not l.strip().startswith('"""')]
    blob = "\n".join(l.rstrip() for l in lines).encode() + b"".join(np.diff(a.astype(np.float32).ravel(), prepend=0).tobytes() for a in arrays)
    sizes = [len(lzma.compress(blob, preset=9 | lzma.PRESET_EXTREME)), len(bz2.compress(blob, 9)),
             len(brotli.compress(blob, quality=11, mode=brotli.MODE_TEXT)), len(zstandard.ZstdCompressor(level=22).compress(blob))]
    return 8.0 * min(sizes)


def stream_of(d: str) -> int:
    return yaml.safe_load(open(d + "/config.yaml")).get("data_stream", 2)


def components(d: str, u, E: np.ndarray, cache: dict) -> dict:
    s = stream_of(d); key = (s, u.alpha)
    if key not in cache:
        P = tasks(u, s); X = universe.corpus(u, 256, stream=s)[0]
        M_tr, G_tr = memorizing(X, P), bayes_for(u, X)
        dL = mom(nll(G_tr, X)) - mom(nll(M_tr, X))
        KM = ksize(inspect.getsource(memorizing), [P]); KG = ksize(inspect.getsource(bayes_for), [universe.global_table(u), np.array([u.alpha])])
        cache[key] = dict(P=P, dL=dL, KM=KM, KG=KG, M={})
    c = cache[key]; ek = (E.shape, hash(E.tobytes()))
    if ek not in c["M"]:
        c["M"][ek] = memorizing(E, c["P"])
    return dict(M=c["M"][ek], dL=c["dL"], KM=c["KM"], KG=c["KG"])


def eta(th, N, dL, KM, KG):
    a, b, g = th
    return g * N ** (1 - a) * dL - np.log(2) * (KM ** b - KG ** b)


def mix(th, N, c, G):
    w = 1 / (1 + np.exp(-np.clip(eta(th, N, c["dL"], c["KM"], c["KG"]), -50, 50)))
    return w * c["M"] + (1 - w) * G, float(w)


def kl(P, H):
    return float((P * (np.log(P + EPS) - np.log(H + EPS))).sum(-1)[:, :-1].mean())


def symkl(P, H):
    return 0.5 * (kl(P, H) + kl(H, P))


def cells(kinds_ckpts, E, cache):
    out = []
    for kind, ck in kinds_ckpts:
        for d in runs(kind):
            u = universe.UniverseConfig(**yaml.safe_load(open(d + "/config.yaml"))["universe"])
            N = 3000 if ck == "step3000.pt" else json.load(open(d + "/metrics.json"))["final_step"]
            out.append(dict(run=d, ck=ck, N=float(N), h=preds([d], E, ck)[0], c=components(d, u, E, cache), G=bayes_for(u, E)))
    return out


def oracle(cell):
    ws = np.linspace(0, 1, 101)
    return min((kl(cell["h"], w * cell["c"]["M"] + (1 - w) * cell["G"]), w) for w in ws)


if __name__ == "__main__":
    cache: dict = {}
    ds = runs("indep"); u = universe.UniverseConfig(**yaml.safe_load(open(ds[0] + "/config.yaml"))["universe"])
    Ef = universe.corpus(u, 512, stream=5)[0]
    fit = cells([("shared", "step3000.pt"), ("shared", "final.pt"), ("indep", "step3000.pt"), ("indep", "final.pt")], Ef, cache)
    def loss(th):
        return float(np.mean([kl(c["h"], mix(th, c["N"], c["c"], c["G"])[0]) for c in fit]))
    best = None
    for a0 in (0.2, 0.5, 0.8):
        for b0 in (0.1, 0.5, 1.0):
            for g0 in (1e-3, 1e-1, 10.0):
                r = minimize(loss, [a0, b0, g0], method="L-BFGS-B", bounds=[(0, 0.999), (0, 2), (0, 1e6)],
                             options=dict(maxiter=1000, maxfun=2000, ftol=1e-7, gtol=1e-7))
                if best is None or r.fun < best.fun:
                    best = r
    th = [float(v) for v in best.x]
    json.dump(dict(theta=th, fun=float(best.fun)), open(str(__import__("pathlib").Path(__file__).resolve().parents[1]) + "/results/calibration/e_e-fit.json", "w"))
    print("theta", th, "fit KL", best.fun, flush=True)
    res = dict(theta=dict(alpha_w=th[0], beta=th[1], gamma=th[2]), fit_kl=float(best.fun),
               components={str(k): dict(dL=v["dL"], KM_bits=v["KM"], KG_bits=v["KG"]) for k, v in cache.items()},
               fit_cells=[dict(run=c["run"], ck=c["ck"], N=c["N"], weight_M=mix(th, c["N"], c["c"], c["G"])[1],
                               oracle_kl_weight=oracle(c)) for c in fit])
    for name, kind, uu in (("centre", "indep", u), ("dev", "dev", universe.UniverseConfig(**yaml.safe_load(open(runs("dev")[0] + "/config.yaml"))["universe"]))):
        E = universe.corpus(uu, 1024, stream=5)[0]; cs = cells([(kind, "final.pt")], E, cache)
        P = np.stack([c["h"] for c in cs]); B = cs[0]["G"]
        Hs = np.stack([mix(th, c["N"], c["c"], c["G"])[0] for c in cs])          # per-run baseline (its own training tasks and N)
        Hm = Hs.mean(0)
        res[name] = dict(S_bayes=stats.systematic_ci(P, B, B=10000), S_wurgaft=stats.systematic_ci(P, Hm, B=10000),
                         E_wurgaft=stats.systematic_ci(P, Hm, B, B=10000), weights_M=[mix(th, c["N"], c["c"], c["G"])[1] for c in cs],
                         symKL_wurgaft=float(np.mean([symkl(c["h"], h) for c, h in zip(cs, Hs)])),
                         symKL_bayes=float(np.mean([symkl(c["h"], B) for c in cs])),
                         oracle=[oracle(c) for c in cs], H2_M_vs_G=float(stats.hellinger2(cs[0]["c"]["M"], B).mean()))
        print(name, json.dumps({k: v for k, v in res[name].items() if k != "oracle"}))
    print("theta", res["theta"], "fit KL", res["fit_kl"])
    json.dump(res, open(str(__import__("pathlib").Path(__file__).resolve().parents[1]) + "/results/calibration/e_e.json", "w"), indent=1)
