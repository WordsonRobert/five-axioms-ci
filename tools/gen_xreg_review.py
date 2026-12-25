#!/usr/bin/env python3
"""Write docs/XREG_REVIEW.md and docs/XREG_CLOSURE.sha256 from the live files (statements are copied, never retyped)."""
import hashlib, re, subprocess, sys, tempfile
from pathlib import Path

R = Path(__file__).resolve().parents[1]; L = R / "lean"
sys.path.insert(0, str(R / "tools"))
import xreg_targets as X  # noqa: E402

MEAN = {
    "softmax_logratio_le": "If two logit vectors agree up to a constant shift within ε, every token's log-probability differs by at most 2ε.",
    "kl_le_of_logit_close": "Same hypothesis: the KL divergence between the two softmax distributions is at most 2ε.",
    "l1_le_of_logit_close": "Same hypothesis: the ℓ¹ distance (twice total variation) between the two distributions is at most e^{2ε} − 1.",
    "attn_mass_bound": "If every other attention score is at least g below key k's score, the attention mass off k is at most (n−1)·e^{−g}.",
    "attn_mass_bound_set": "Group version: if every key outside set A scores at least g below a key k in A, the mass outside A is at most |Aᶜ|·e^{−g}.",
    "expInterval_sound": "For |q| ≤ 2^k (and n > 0), the rational bounds expLo/expHi used by the certificates really enclose exp(q).",
    "class_lower_bound": "Representability lower bound: a readout softmax(A + γ·attention-average of tokens), with A and γ fixed, that is within δ (log-ratio) of the Dirichlet-Bayes predictor on two {s, y0}-contexts with counts N₁, N₂ must have δ ≥ |log((N₂ + αQ(y0))/(N₁ + αQ(y0)))|/8.",
    "logits_causal": "The network as specified is causal: logits at position i depend only on tokens at positions ≤ i.",
    "invSqrt_enclose": "Squaring certifies bounds on 1/√v: if lo²·v ≤ 1 ≤ hi²·v then lo ≤ 1/√v ≤ hi.",
    "ln0_perturb": "LayerNorm (without affine) moves by at most 2ρ/(σ − ρ/√n) when its input is perturbed by a vector of norm ≤ ρ.",
    "nrm_mul_le": "Multiplying a vector coordinate-wise by γ scales its norm by at most max|γ|.",
    "hellinger_transfer": "If network and mechanism logits agree within ε (up to centring) in every context, their Hellinger distances from any reference differ by at most (e^ε − 1)/√2.",
    "matched_mass_closed_form": "Closed form of the attention mass on a match set S when matches get a score bonus β.",
    "matched_mass_mono": "That matched mass increases with β, so leakage to non-matches shrinks as the induction score sharpens.",
    "iv_mem_add": "Interval arithmetic is sound for addition.",
    "iv_mem_mul": "Interval arithmetic with outward rounding is sound for multiplication.",
    "iv_mem_dot": "Interval arithmetic is sound for dot products of lists.",
    "l1_leak_sound": "Generic layer-1 certificate: if all its vector and query checks pass, then in every context position i puts at least 1 − λ/2^30 attention on position i − 1.",
    "hellinger_transfer_avg": "Context-dependent version of hellinger_transfer: the bound uses the root-mean-square of (e^{ε(c)} − 1) over contexts.",
    "softmax_l1_osc": "If two score vectors differ by a shift that stays in [lo, hi], their softmaxes are within e^{hi−lo} − 1 in ℓ¹.",
    "mix_dev": "Two probability vectors mixing the same value vectors give outputs that differ by at most ‖a − b‖₁ times the values' radius.",
    "logit_ln_perturb": "Perturbing the final-LayerNorm input by norm ρ moves each output logit by at most ‖γ⊙u‖·2ρ/(σ − ρ/√n).",
    "a0_layer1_leak": "On the real trained A0 seed-0 checkpoint, for all 8^63 contexts: layer-1 attention from position i to i − 1 is at least 1 − λ/2^30, with λ read from the certified table.",
    "a0s1_layer1_leak": "Same theorem for the independently trained seed 1 (its own weights and λ table).",
    "a0s2_layer1_leak": "Same theorem for seed 2.",
    "a0s3_layer1_leak": "Same theorem for seed 3.",
    "a0s4_layer1_leak": "Same theorem for seed 4.",
    "a0_l2b_30": "On the real A0 seed-0 checkpoint, for every context, query position 1 ≤ i ≤ 30 and key j ≤ i: the trained layer-2 attention score is within Δ̂[i, j, λ-buckets, matched]/2^20 of the read-off score.",
}


def stmts(f):
    s = (L / f).read_text()
    return [(m[2], m[1]) for m in re.finditer(r"^(theorem (\S+).*?:= by sorry)", s, re.M | re.S)]


def sh(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def udiff(path, new):
    with tempfile.NamedTemporaryFile("w", suffix=".new", delete=False) as t:
        t.write(new)
    out = subprocess.run(["diff", "-u", "--label", f"a/{path}", "--label", f"b/{path}", str(R / path), t.name],
                         capture_output=True, text=True).stdout
    Path(t.name).unlink()
    return out


cl = X.closure()
(R / "docs/XREG_CLOSURE.sha256").write_text("".join(f"{sh(R / f)}  {f}\n" for f in cl))
names = X.names()
new = {"lean/comparator.json": X.comparator(), "lean/lakefile.toml": X.lakefile(), "tools/gates/protected.txt": X.protected()}
o = []
w = o.append
w("# X-REG review: registering the Locking-In, A8 and A10 statements with Comparator\n")
w("Prepared by the agent for the author. **Nothing here has been applied.** Generated by `tools/gen_xreg_review.py` from the live files, "
  "so every statement below is copied byte-for-byte from `lean/WIP/*.lean`, not retyped. "
  "Apply with `tools/apply_xreg.sh`: it shows these diffs, asks for confirmation, applies them, re-protects the files and refreshes the hash manifest.\n")
w("## What this does and why\n")
w("- `lean/comparator.json` names **one** challenge module and **one** solution module (Comparator has no list form), "
  "so the request adds two thin wrapper modules and points the config at them:\n"
  "  - `lean/WIP/ChallengeX.lean` imports `Challenge` (unchanged, frozen) plus `WIP.Explain`, `WIP.A8` and `WIP.L2B`, the `FrozenX` statements with `by sorry`.\n"
  "  - `lean/SolutionX.lean` imports `Solution` (unchanged) plus the check modules that prove each `FrozenX` statement (`ExplainCheck`, `A8/Check`, `A8/S{1..4}/Check`).\n"
  "- The 27 frozen round-1–4 names stay in the list. They are still matched against `Challenge.lean`'s statements, now reached through `WIP.ChallengeX`.\n"
  "- `lean/lakefile.toml` gets two `lean_lib` entries so Lake can build those modules. Neither is a default target, so `lake build` and gate G4 are unchanged; "
  "`lake-manifest.json` is unchanged (checked).\n"
  "- `tools/gates/protected.txt` gains the **challenge closure**, every project file `WIP.ChallengeX` imports. Comparator trusts that closure, "
  "so it must not stay agent-editable: weakening a statement there would otherwise still pass Comparator.\n"
  f"- Statements registered: **{len(names)}** `FrozenX` names (22 generic, 5 A8 seed instances). `FrozenX.a0_l2b_30` is **not yet** in the list: "
  "its kernel run is still in progress. When it completes, the agent adds `import FiveAxioms.L2B.Check` to `lean/SolutionX.lean`, and re-running "
  "`tools/apply_xreg.sh` then shows a one-line diff adding that name. `FrozenX.a0_l2b` (N = 56) is BLOCKED(cost) and AMENDED-PENDING (AMENDMENT-REQUEST L2B-N); it is never registered.\n")
w("### Agent-side changes already committed with this review (not protected)\n")
w("- `lean/WIP/Explain.lean` now imports `FiveAxioms.Softmax` and `FiveAxioms.ExplainDefs` instead of the root `FiveAxioms`; `lean/WIP/A8.lean` imports "
  "`ExplainDefs` instead of `Explain`. The statements themselves are unchanged. Before, the challenge closure would have contained the proofs, and the WIP "
  "files clashed with `ExplainCheck` on names. Now the closure contains only definitions and generated data.\n"
  "- `tools/check_explain.py` was updated for the new import header. The regenerated `ExplainCheck.lean` is byte-identical.\n"
  "- New: `lean/WIP/ChallengeX.lean`, `lean/SolutionX.lean`, `tools/xreg_targets.py` (single source of the target file contents), this generator, "
  "`tools/apply_xreg.sh`, `docs/XREG_CLOSURE.sha256`.\n"
  "- `state/TASKS.md`: task `XREG1` (DONE, the 27 registered names) and `XREG2` (BLOCKED(kernel), `a0_l2b_30`). Gate G7's default partial mode "
  "judges only names listed under DONE tasks, so without this entry it would silently skip the new names.\n")
w("### Checks run by the agent\n")
w("- `WIP/Explain`, `WIP/A8`, `WIP/L2B` and `WIP/ChallengeX` compile to `.olean` with only `sorry` warnings (outside the repo build dir). "
  "`#check` shows `FrozenX.a0_l2b_30`, `FrozenX.mix_dev` and `Frozen.plateau_unique` resolve from `WIP.ChallengeX`.\n"
  "- `SolutionX`'s imports compile; `#print axioms` gives [propext, Classical.choice, Quot.sound] for `FrozenX.a0s4_layer1_leak`, "
  "`FrozenX.mix_dev` and `Frozen.plateau_unique`.\n"
  "- In a scratch copy with the new lakefile, `lake build WIP.ChallengeX --no-build` and `lake build SolutionX --no-build` resolve both targets "
  "(a made-up target gives `unknown target`), and `lake-manifest.json` is unchanged.\n"
  "- Not run: `lake comparator` itself (the agent may not edit the config) — `tools/apply_xreg.sh` prints the command.\n")
w("### Cost and risk of the full G7 run after applying\n")
w("- Comparator re-exports `SolutionX` and replays it in the Lean kernel and in nanoda. The A8 instance proofs are about 1 000 `decide +kernel` "
  "declarations per seed (a few CPU-hours per seed when built here), so the replay is expected to take on the order of 10–15 CPU-h in Lean plus the nanoda time. "
  "Adding `a0_l2b_30` later adds about 17 CPU-h more. The export of the generated data modules may be large. **None of this has been measured**: nanoda "
  "was only tried on a small L2-B module (it accepted all 7 173 declarations).\n"
  "- If that is too slow for your machine, `tools/apply_xreg.sh --generic-only` registers just the 22 generic statements (cheap). Re-running it "
  "without the flag later adds the instances.\n"
  "- Comparator's assumptions apply as always: run it from a clean `.lake` (or a trusted pre-built one), not as root, with bubblewrap installed.\n")

w("## (a) Exact diffs\n")
w("Produced by `tools/xreg_targets.py` against the current files; `tools/apply_xreg.sh` recomputes and shows these same diffs before asking.\n")
for p, s in new.items():
    w(f"### `{p}`\n")
    w("```diff\n" + udiff(p, s) + "```\n")

w("## (b) Every statement being registered, verbatim\n")
w("Context for all `FrozenX` statements: `open FiveAxioms Real Finset` (`WIP/Explain.lean`) or `open FiveAxioms` (`WIP/A8.lean`, `WIP/L2B.lean`), "
  "inside `namespace FrozenX`. The proofs in the check modules restate each one verbatim (generated), and Comparator checks the elaborated types are identical.\n")
reg = set(names)
k = 0
for f in ["WIP/Explain.lean", "WIP/A8.lean", "WIP/L2B.lean"]:
    w(f"### From `lean/{f}`\n")
    for n, body in stmts(f):
        full = f"FrozenX.{n}"
        if full in reg:
            k += 1; tag = ""
        elif n == "a0_l2b_30":
            tag = " — *registered later, when the L2-B kernel run completes (see above)*"
        else:
            tag = " — *not registered (N = 56, BLOCKED(cost), AMENDED-PENDING)*"
        w(f"**{k if full in reg else '–'}. `{full}`**{tag}  \n{MEAN.get(n, '(see doc comment)')}\n")
        w("```lean\n" + body + "\n```\n")
w("Definitions that the instance statements mention (all in the protected closure): `X.L1W.attn` and the leak table type in "
  "`lean/FiveAxioms/ExplainDefs.lean`; `X.L2Stmt`, `X.L2W.snet`, `X.L2W.sM`, `bkt`, `lamP`, `prv` in `lean/FiveAxioms/L2BDefs.lean`; "
  "the checkpoint weights `A8.D0.θ`, `A8.D{1..4}.θ`, `L2B.D0.θ` (exact float32 values as dyadic rationals, sha256 of the A0 seed-0 checkpoint 77669cdb…3227) "
  "and the tables `A8.D*.lam`, `L2B.D0.dhat` in the generated data modules.\n")

w("## (c) Hash updates needed\n")
w("1. **Trust manifest `/etc/fiveax/FROZEN.sha256`** (gate G1, outside the repo). After the edits, regenerate it with `make freeze` "
  "(= `.venv/bin/python tools/gates/freeze.py freeze`, needs write access to `/etc/fiveax`). It hashes every file matched by `protected.txt`, so it "
  f"picks up the three edited files and the {len(cl) - 2} closure files that become protected (`Challenge.lean` and `Defs.lean` already are). `tools/apply_xreg.sh` first runs `freeze.py verify` and refuses to "
  "continue if anything else has drifted, then freezes and verifies again.\n")
w("2. **Edited protected files**, sha256 now → after:\n")
w("| File | Now | After |\n|---|---|---|")
for p, s in new.items():
    w(f"| `{p}` | `{sh(R / p)[:16]}…` | `{hashlib.sha256(s.encode()).hexdigest()[:16]}…` |")
w("")
w(f"3. **Newly protected files**: `docs/XREG_CLOSURE.sha256` lists the sha256 of all {len(cl)} challenge-closure files at the commit of this review. "
  "`tools/apply_xreg.sh` checks them with `sha256sum -c` before applying, so what you protect is exactly what was reviewed. Non-generated ones:\n")
w("| File | sha256 |\n|---|---|")
for f in cl:
    if not re.search(r"L2B/[ASQ]\d+\.lean$", f):
        w(f"| `{f}` | `{sh(R / f)[:16]}…` |")
w("")
w("4. **Not changed**: `lean/lake-manifest.json` (the new `lean_lib`s add no dependency) and `lean/lean-toolchain`. `explain/W2/lean.sha256` is the dated W2 "
  "reproducibility snapshot. It is already stale for later files and is left as it is; the final bundle (`explain/HASHES`) records current hashes.\n")
w("## How to apply\n")
w("```bash\ncd five-axioms\nbash tools/apply_xreg.sh                 # or: --generic-only\n"
  "# then the full Comparator gate (long, see the cost note above):\n"
  "PARTIAL_OK=0 bash tools/gates/comparator.sh\n```\n")
w("Afterwards, set AMENDMENT-REQUEST X-REG in `state/DECISIONS.md` to APPLIED (the script prints the line to paste).\n")
(R / "docs/XREG_REVIEW.md").write_text("\n".join(o))
print(f"docs/XREG_REVIEW.md: {len(names)} registered names, {len(cl)} closure files")
