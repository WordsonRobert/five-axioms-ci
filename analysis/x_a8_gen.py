"""A8: generate the layer-1 certificate for A0 seed 0 as lean data (lean/FiveAxioms/A8/Data.lean) and chunked kernel checks."""
from __future__ import annotations
import hashlib, json, sys
from pathlib import Path
import numpy as np, torch, yaml
from fiveax.data import universe
from fiveax.explain import cert_l1
from fiveax.models.attn_only import Transformer

ROOT = Path(__file__).resolve().parents[1]
T = 63


def write_chunks(seed: int) -> None:
    """Chunk files for seed >= 1 (seed-0 files are the original ones): same checker, one declaration per check."""
    so = ROOT / f"lean/FiveAxioms/A8/S{seed}"; D = f"D{seed}"; ns = f"FiveAxioms.A8.S{seed}"
    hdr = f"import FiveAxioms.A8.S{seed}.Data\nopen FiveAxioms FiveAxioms.A8\nnamespace {ns}\nset_option maxRecDepth 100000\n\n"
    (so / "Cols.lean").write_text(hdr + f"theorem cols : {D}.chkCols = true := by decide +kernel\n\nend {ns}\n")
    for t in range(8):
        items = "".join(f"theorem v{t}_{k} : {D}.chkVec {t} {k} = true := by decide +kernel\n" for k in range(63))
        comb = f"\ntheorem vec{t} (k : Fin 63) : {D}.chkVec {t} k = true := by\n  fin_cases k\n" + "".join(f"  · exact v{t}_{k}\n" for k in range(63))
        (so / f"V{t}.lean").write_text(hdr + items + comb + f"\nend {ns}\n")
    for b in range(8):
        items = "".join(f"theorem q{b}_{i} : {D}.chkQuery {b} {i} = true := by decide +kernel\n" for i in range(63))
        comb = f"\ntheorem qb{b} (i : Fin 63) : {D}.chkQuery {b} i = true := by\n  fin_cases i\n" + "".join(f"  · exact q{b}_{i}\n" for i in range(63))
        (so / f"Q{b}.lean").write_text(hdr + items + comb + f"\nend {ns}\n")
    imps = "\n".join(["import FiveAxioms.Explain", f"import FiveAxioms.A8.S{seed}.Cols"] + [f"import FiveAxioms.A8.S{seed}.V{t}" for t in range(8)]
                     + [f"import FiveAxioms.A8.S{seed}.Q{b}" for b in range(8)])
    (so / "Main.lean").write_text(f"""{imps}
/-! A8 on A0 seed {seed} (A9 step 2): all-contexts layer-1 previous-token theorem. -/
open FiveAxioms FiveAxioms.A8
namespace {ns}

theorem vall (t : Fin 8) : ∀ k, {D}.chkVec t k = true := by
  fin_cases t
""" + "".join(f"  · exact vec{t}\n" for t in range(8)) + f"""
theorem qall (b : Fin 8) : ∀ i, {D}.chkQuery b i = true := by
  fin_cases b
""" + "".join(f"  · exact qb{b}\n" for b in range(8)) + f"""
theorem layer1_leak (c : Fin 63 → Fin 8) (i j : Fin 63) (hij : j.val + 1 = i.val) :
    1 - ({D}.lam (c j) (c i) i : ℝ) / 2 ^ 30 ≤ {D}.θ.attn c i j :=
  ProvedX.l1_leak_sound {D} (by change 0 < 8; norm_num) (by change ((8 : ℕ) : ℝ) ^ 2 = ((64 : ℕ) : ℝ); norm_num) cols vall qall c i j hij

end {ns}
""")
    (so / "Check.lean").write_text(f"""import FiveAxioms.A8.S{seed}.Main
/-! The seed-{seed} statement exactly as declared before proof in `lean/WIP/A8.lean`, closed by the proof. -/
open FiveAxioms
namespace FrozenX
theorem a0s{seed}_layer1_leak (c : Fin 63 → Fin 8) (i j : Fin 63) (hij : j.val + 1 = i.val) :
    1 - (A8.{D}.lam (c j) (c i) i : ℝ) / 2 ^ 30 ≤ A8.{D}.θ.attn c i j := A8.S{seed}.layer1_leak c i j hij
end FrozenX
""")


def main() -> None:
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    dd = ROOT / f"explain/checkpoints/a0-s{seed}"; c = yaml.safe_load(open(dd / "config.yaml")); u = universe.UniverseConfig(**c["universe"])
    m = Transformer(u.vocab, d=64, layers=2, heads=1, max_len=u.T); m.load_state_dict(torch.load(dd / "final.pt")); m.eval()
    C = cert_l1.certify(cert_l1.weights_of(m, T), T)
    out = ROOT / "lean/FiveAxioms/A8"; out.mkdir(exist_ok=True)
    data = cert_l1.lean_data(C, f"D{seed}")
    if seed == 0:                                   # seed 0: original paths
        (out / "Data.lean").write_text(data)
    elif "--lean" in sys.argv:                      # A9 step 2: seeds 1-4 are kernel-checked too
        so = out / f"S{seed}"; so.mkdir(exist_ok=True); (so / "Data.lean").write_text(data); write_chunks(seed)
    lam = np.array(C["lam"], dtype=float) / 2 ** 30                       # [a, b, i]
    summ = dict(checkpoint_sha256=hashlib.sha256(open(dd / "final.pt", "rb").read()).hexdigest(),
                data_sha256=hashlib.sha256(data.encode()).hexdigest(), kernel_checked=(seed == 0 or '--lean' in sys.argv),
                frac_le={str(t): float(np.mean(lam[:, :, 1:57] <= t)) for t in (0.01, 0.05, 0.1, 0.2, 0.5)},
                frac_trivial=float(np.mean(lam[:, :, 1:] >= 1)), mean_lam_clean=float(lam[:, :, 1:57].mean()),
                lam=[[[round(float(lam[a, b, i]), 6) for i in range(T)] for b in range(C["K"])] for a in range(C["K"])])
    (ROOT / "results/explain").mkdir(parents=True, exist_ok=True)
    json.dump(summ, open(ROOT / f"results/explain/a8-cert{'' if seed == 0 else f'-s{seed}'}.json", "w"))
    print({k: v for k, v in summ.items() if k != "lam"})


if __name__ == "__main__":
    main()
