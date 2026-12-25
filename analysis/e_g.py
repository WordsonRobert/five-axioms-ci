"""E-G: held-out predictions for both plans, written to staging/prereg/predictions (prereg/ is frozen under B1). NO TAG.
Per test condition: <name>.npz with
  bayes [n, T, V] float32  convergence plan (H1–H3 target: the Bayes predictor p*; zero on fact-token rows, `mask` marks scored rows)
  v8    [n, T, V] float32  departure plan (V8, λ and c fitted on the centre, E-B; the condition's coupled L2 enters as λ when larger)
  mask  [n, T]   bool      positions whose next token is a chain token (p* defined)
Evaluation documents: 1 024 stream-5 documents of the condition (AGENT-DECIDED, matching the calibration analysis; GRID's 64 is too few for
document-bootstrap CIs). Reads no model output. timing.json: the qualitative timing predictions (H5–H9). MANIFEST.sha256 hashes every file."""
import hashlib, json, sys
from pathlib import Path
import numpy as np
from e_b import theory
from fiveax.data import bayes, universe
from fiveax.prereg import grid

ROOT = Path(__file__).resolve().parents[1]; OUT = ROOT / "staging/prereg/predictions"


def chain_bayes(u: universe.UniverseConfig, E: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """p* over chain tokens, padded to the full vocabulary; rows whose current or next token is a fact token are masked out."""
    V = u.vocab; n, T = E.shape; out = np.zeros((n, T, V), np.float32)
    mask = (E < u.K); mask[:, :-1] &= E[:, 1:] < u.K; mask[:, -1] = False
    Ec = np.where(E < u.K, E, 0)
    out[..., :u.K] = bayes.pstar(Ec, universe.global_table(u), u.alpha)
    return out, mask


if __name__ == "__main__":
    g = grid.load(); b8 = json.load(open(ROOT / "results/calibration/e_b-fit-V8.json"))["best"]; OUT.mkdir(parents=True, exist_ok=True)
    for name in sys.argv[1:] or list(g["test"]):
        u, t = grid.condition(g, name)
        E = universe.corpus(u, 1024, stream=5)[0]
        B, mask = chain_bayes(u, E)
        lam = max(b8["lam"], getattr(t, "l2", 0.0) or 0.0)
        V8, s = theory(u, "V8", lam, b8["c"], 1.0, E)
        np.savez_compressed(OUT / f"{name}.npz", bayes=B, v8=V8.astype(np.float32), mask=mask)
        print(name, u.K, u.T, u.alpha, "lam", lam, "resid", s.grad_norm, "scored rows", int(mask.sum()))
    timing = dict(
        source="T3.5 accumulated_gain_ratios, greedy_order, entered_of_accGain (Challenge2), SGD arm (GRID timing_arm)",
        H5_H8=dict(init_small=dict(prediction="each escape time t_k later than at the centre (slope of t_k on log(1/σ₀) > 0)"),
                   init_large=dict(prediction="each t_k earlier than at the centre"),
                   ratio=dict(prediction="t2/t1 approaches g1/g2 and (t2-t1)/t1 approaches g1/g2 - 1 as σ₀ decreases; gains estimated from "
                                         "the centre σ₀ sweep (E-C protocol) and frozen")),
        H9=dict(prediction="a stage order differs from the greedy constant-gain order only when the accumulated gain of the later-gain feature "
                           "exceeds log(θ/σ₀)+C first (entered_of_accGain)", conditions=["alpha_1", "T_128"]))
    json.dump(timing, open(OUT / "timing.json", "w"), indent=1)
    files = sorted(p for p in OUT.iterdir() if p.name != "MANIFEST.sha256")
    (OUT / "MANIFEST.sha256").write_text("".join(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.name}\n" for p in files))
    print("manifest", len(files))
