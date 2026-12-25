# Five-Axioms Programme: everything done so far

Last updated 2026-12-23, at commit `4d7d8e6` plus this file. 93 commits on `main`. Nothing has been pushed (there is no remote).
Nothing was trained or evaluated on a held-out (test) condition. `prereg-v1` has not been tagged. No `native_decide` anywhere.
Every Lean result uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

---

## 0. One-paragraph summary

The programme ran in two phases.

**Phase 1 (rounds 1–4, finished 22 Dec).** I built a Lean library about a convex "readout" model of a transformer trained on Markov-chain documents:
- 27 frozen statements, accepted by Comparator on both kernels, plus 16 round-4 statements, all proved.
- CPU experiments: a network sits a small, reproducible distance from Bayes (about 2.4× seed noise), and none of the declared theories explains that distance.

**Phase 2 ("Locking In", 22–23 Dec).** The goal was to prove in Lean that a real trained transformer's logits are within ε of a mechanism read off its weights, for every context.
- **That goal is blocked.** On the only model where the circuit forms in every seed, the worst-case error is about as large as the logits themselves, on all five seeds. So any true all-contexts ε would say nothing.
- Instead I proved:
  1. a kernel-checked theorem about the real checkpoint that covers **all 8^63 contexts**: layer-1 attends to the previous token with a certified lower bound;
  2. a set of general theorems (softmax and KL transfer, Hellinger transfer, LayerNorm bounds, a representability lower bound, interval arithmetic).
- Empirically the read-off mechanism explains 89–92% of the network's departure from Bayes; the pre-registered success threshold was 80%.
- A negative-result paper, `paper/explain.pdf`, writes all of this up.

---

## 1. Where to look

| What | File |
|---|---|
| This summary | `DONE.md` |
| Locking-In outcome report | `explain/FINAL_REPORT.md` |
| Negative-result paper (Locking In) | `paper/explain.tex` → `paper/explain.pdf` |
| Round-1–4 paper | `paper/main.tex` → `paper/main.pdf` |
| Round-1–4 final report | `docs/FINAL_CPU_REPORT.md` |
| Locking-In plan (your upload) | `explain/PLAN_LOCKING_IN.md` |
| Pre-registration (written before any training) | `explain/EXPLAIN_PREREG.md` |
| Every amendment and finding (A1–A8.1, X1–X7) | `explain/AMENDMENTS.md` (hashes in `explain/HASHES`) |
| Reproducibility bundle | `explain/W2/` (weight hashes, Lean hashes, `#print axioms`, rebuild steps) |
| Whole repo as one file | `five-axioms.bundle` (`git clone five-axioms.bundle`) |
| Status, decisions, blockers | `state/STATUS.md`, `state/DECISIONS.md`, `state/BLOCKERS.md` |
| Numbers behind everything | `results/explain/*.json` (Locking In), `results/calibration/*.json` (rounds 1–4) |

---

## 2. Phase 2: Locking In (in detail)

### 2.1 Setting
- **Data.** Documents over K = 8 tokens. Each document follows its own random Markov chain. Bayes-optimal prediction is the Dirichlet posterior mean (N_ab + αQ_b)/(N_a + α).
- **Target model A0.** 2 layers, 1 head, attention-only, pre-LayerNorm, d = 64, context 64.
  - Seed 0 is the pre-declared target; seeds 1–4 replicate it.
  - Checkpoints are in `explain/checkpoints/a0-s{0..4}/`. Seed 0's sha256 is `77669cdb…3227`.
- **Evaluation domain.** Training feeds `x[:, :-1]`, so only the first 63 positions are ever trained. All evaluation uses those 63 (fixed in A4.1).

### 2.2 Order of work (commit by commit, condensed)
1. **T0.1:** retired the old thesis (`docs/RETIRED_THESIS.md`).
2. **T0.2:** pre-registered the read-off formulas, the gate, ε_target, H1–H3 and the success criterion E_M ≥ 0.80, before any training.
3. **E1:** built ExplainNet (no LayerNorm), trained M-S (K4 T32 d16, 5 seeds); the gate passed in all seeds.
4. **E4:** read-off library `fiveax/explain/mech.py` with a brute-force test.
5. **A1:** switched to fixed 60k-step training (disclosed). **FINDING X1:** the pre-registered mechanism does not describe M-S, because its layer 1 is not a previous-token head.
6. **L3, L2, L10, L1** proved (see §2.4).
7. **E3:** exact dyadic weight export with sha256 and a float64 round trip (`fiveax/explain/export.py`).
8. **A2:** changed target to pre-declared candidates C1–C4 (cosine learning rate) with an acceptance test fixed in advance. All four were rejected (**FINDING X2**).
9. **A3:** your decision (branches A and B). **X2 check:** the LayerNorm-free d64 model was rejected, so Branch B applied: target = A0.
10. **A4:** LayerNorm read-off (post hoc, disclosed). **A5:** position classes by causal closure (post hoc, disclosed).
11. **LN infrastructure, L12, L7 core, L4a** proved.
12. **E5 on seed 0, FINDING X4:** adversarial ε is about the logit scale.
13. **E6:** E_M = 0.889 on seed 0, a success; all seeds were scored.
14. **A6/R4:** a grid of smaller LayerNorm models. None formed the circuit in all seeds (**FINDING X5**), so Branch B was blocked.
15. **A7, Branch A (C5–C7):** all failed (**FINDING X6**). Both branches had failed, so per A3 the negative write-up became the paper.
16. **A8:** declared and proved the all-contexts layer-1 theorem; A8.1 refactored the checker.
17. **Wrap-up:** final report, A8 seed tables, paper W1, bundle W2, status and the X-REG amendment request, E5 replication (**FINDING X7**).

### 2.3 Headline theorem (new): `FiveAxioms.A8.a0_layer1_leak`

> For every context c ∈ [8]^63 and every position 1 ≤ i ≤ 62, the trained A0 seed-0 model's layer-1 attention from position i to
> position i−1 is **at least 1 − λ(c_{i−1}, c_i, i)**.

- **What "attention" means here.** Exact real-number arithmetic on the checkpoint's actual float32 weights. It includes LayerNorm (ε = 10⁻⁵), the query/key maps, the 1/√64 scaling and the causal softmax.
- **What λ is.** A certified 8 × 8 × 63 table.
- **How good λ is** (`results/explain/a8-cert.json`), at clean positions 1–56:

| λ ≤ | Share of (prev, current, position) triples |
|---|---|
| 0.05 | 38% |
| 0.1 | 64% |
| 0.2 | 85% |
| 0.5 | 99% |
| trivial (λ = 1), all positions | 8.2% |

- **On 4096 real corpus contexts** (`results/explain/a8-coverage.json`):
  - Guaranteed mean previous-token attention at clean positions: **0.897**. The model's actual mean is **0.958**.
  - The guarantee is ≥ 0.9 for 63% of (context, position) pairs and ≥ 0.8 for 86%.
  - Zero violations.
- **Seed replication.** The same exact integer algorithm, run in Python, gives a mean λ at positions 1–56 of 0.103, 0.120, 0.107, 0.101, 0.099 for seeds 0–4. Only seed 0 was kernel-checked; that takes about 3 CPU-hours per seed.

**How it is proved:**
1. **Generic soundness theorem `ProvedX.l1_leak_sound`** (in `lean/FiveAxioms/Explain.lean`), built from:
   - exact rational centring for LayerNorm;
   - a 1/√variance enclosure checked by squaring (`invSqrt_enclose`);
   - outward-rounded dyadic interval arithmetic for queries, keys and scores (`ivQ_mem`, `iv_mem_dotFin`, `q_mem`, `k_mem`, `score_mem`);
   - the bound exp(−y) ≤ 1/T₈(y), where T₈ is the 8th-order Taylor polynomial (`termInt_sound`);
   - the softmax lower bound attn ≥ 1/(1 + Σ exp(U_k − L)) (`attn_lb`).
2. **Integer checker** (`L1Data.chkCols`, `chkVec`, `chkQuery` in `ExplainDefs.lean`), run with `decide +kernel` as **1009 small theorems**:
   - `lean/FiveAxioms/A8/Cols.lean`: 1 check;
   - `V0–V7.lean`: 504 vector checks;
   - `Q0–Q7.lean`: 504 query checks.
   - Each check took about 8–15 s, roughly 3 CPU-hours in total. Memory is about 3.6 GB per file, so at most 3 files run at a time.
3. **Data.** `lean/FiveAxioms/A8/Data.lean` (3.8 MB) is generated by `analysis/x_a8_gen.py` from the checkpoint and regenerates byte-identically.
4. **Combination.** `A8/Main.lean` combines the parts. `A8/Check.lean` re-states the theorem exactly as declared before the proof (`lean/WIP/A8.lean`) and closes it.

### 2.4 Target-independent theorems proved (`lean/FiveAxioms/Explain.lean`, 62 theorems)

| Plan item | Theorem(s) | What it says |
|---|---|---|
| L3 | `softmax_logratio_le`, `kl_le_of_logit_close`, `l1_le_of_logit_close`, `attn_mass_bound(_set)` | Logits within ε imply log-ratio ≤ 2ε, KL ≤ 2ε, an ℓ1 bound, and attention-mass bounds from score margins. |
| L2 | `expInterval_sound` | Certified rational/dyadic enclosures of exp. |
| L1 | `attn_congr`, `layer_congr`, `logits_causal` | Exact real semantics of the network; causality. |
| L10 | `class_lower_bound` (+ `attnAvg_invariant`, `combo_*`) | No logit-linear attention readout matches Bayes at two counts within δ < \|log((N₂+αQ)/(N₁+αQ))\|/8. |
| LN infrastructure | `invSqrt_enclose`, `ln0_perturb`, `nrm_*`, `cent_*` | ‖LN(x+r) − LN(x)‖ ≤ 2ρ/(σ − ρ/√d); certified 1/√ enclosures. |
| L12 (generic) | `hellinger_transfer` | \|√S(net) − √S(M)\| ≤ (e^ε − 1)/√2. |
| L7 core | `matched_mass_closed_form`, `matched_mass_mono` | Closed form of the leaked attention mass (the H1 term); monotone in sharpness β. |
| L4a | `iv_mem_add`, `iv_mem_mul`, `iv_mem_dot` | Soundness of outward-rounded interval arithmetic. |
| A8 | `l1_leak_sound` and its helpers | See §2.3. |

The statements (`FrozenX.*`) were committed before their proofs in `lean/WIP/Explain.lean` (18 statements). `lean/FiveAxioms/ExplainCheck.lean` restates each one verbatim and closes it with its proof.

**Gates at the final commit:** `ALL GATES PASSED (LITE=1)`.
- G6: 249 theorems use only the three standard axioms.
- Forbidden-token scan clean; build green; pytest 67 passed; mypy clean.

### 2.5 Empirical findings

**The textbook circuit only forms reliably in A0.**

| Models | Runs | Layer-1 prev mass | In-context gain | Verdict |
|---|---|---|---|---|
| M-S (no LN, K4 T32 d16) | 5 | 0.36–0.72 | n/a | X1: pre-registered mechanism off by about the logit scale |
| No-LN candidates C1–C4, X2 d64, C5–C7 | 37 | 0.06–0.75 | 0.40–0.87 | X2/X6: never in all seeds |
| Smaller LN models (R4 grid S1–S8) | 40 | n/a | n/a | X5: at most 4 of 5 seeds per size pass prev ≥ 0.85 |
| **A0** (LN, d64) | 5 | clean prev-token heads | n/a | forms in all seeds → target |

**E5: the all-contexts logit error on A0 is too large to be informative** (seed 0; centred ℓ∞ logit error; logit scale 1.88):

| Regime N_c | Clean, random mean | Clean, random max | Clean, adversarial max | Late, adversarial max |
|---|---|---|---|---|
| 0 | 0.037 | 0.43 | 0.71 | 0.75 |
| 1 | 0.089 | 1.52 | 2.34 | 3.17 |
| ≥ 2 | 0.119 | 1.77 | 2.40 | 3.51 |

- X7 replication: the maximum adversarial error at clean positions is 2.40 / 2.58 / 2.98 / 2.59 / 2.29 on seeds 0–4. The logit scale is 1.80–1.94 and the random means 0.100–0.119.
- A sound norm-chain certificate is vacuous at the second LayerNorm (worst-case leak × value spread is 5–9, against σ ≥ 0.34).

**E6: the mechanism explains the departure from Bayes on distribution.**
- Explained departure E_M = **0.889, 0.911, 0.896, 0.917, 0.902** (seeds 0–4); success threshold 0.80.
- At counts N ≥ 10 (seed 0), the weight on in-context evidence is: network 0.729, mechanism 0.707, Bayes 0.760.
- Ablation of the weight gap: finite-sharpness leakage H1 = −0.088, recency H3 = +0.036, readout H2 = −0.002. **Leakage drives the underweighting.**
- Underweighting relative to Bayes appears in 81 of the 82 runs where it was checked.

### 2.6 Amendments and findings log (`explain/AMENDMENTS.md`)
- **A1:** fixed 60k-step training.
- **A2:** new candidate targets with a fixed acceptance test.
- **A3:** your decision on branches A/B and the seed protocol.
- **A4:** LayerNorm read-off, plus the T−1 evaluation fix (post hoc, disclosed).
- **A5:** causal-closure position classes (post hoc, disclosed).
- **A6:** R4 grid of smaller LN models.
- **A7:** Branch A candidates C5–C7.
- **A8:** layer-1 all-contexts theorem.
- **A8.1:** checker refactor. It added a hypothesis, `chkCols`, that the kernel discharges; semantics and conclusion are unchanged.
- **Findings X1–X7:** as in §2.2 and §2.5.

### 2.7 Code added (Python)
- `fiveax/explain/mech.py`, `mech_ln.py`: read-off (no-LN and LN), mechanism logits, network forward pass, regimes.
- `fiveax/explain/export.py`: exact dyadic export.
- `fiveax/explain/cert_l1.py`: integer twin of the Lean checker, plus the Lean data generator (mypy strict clean).
- `fiveax/train/trainer.py`: optional cosine schedule; defaults unchanged.
- **Analysis scripts in `analysis/`:**
  - acceptance: `x_accept.py`, `x_accept7.py`, `x_r4.py`;
  - read-off: `x_mech_ln.py`;
  - experiments: `x_e5.py`, `x_e6.py`;
  - A8: `x_a8_gen.py`, `x_a8_cov.py`;
  - paper numbers: `paper_numbers.py`.
- **Tests:** `tests/unit/test_export.py`, `test_mech_ln.py` (and others for `mech`). The locked tests are untouched.
- **Configs:** `configs/explain/` (M-S, C1–C7, x2-noln-d64, R4 S1–S8).

---

## 3. Phase 1: rounds 1–4 (summary; details in `docs/FINAL_CPU_REPORT.md`)

**Lean**
- 27 frozen statements in `lean/Challenge.lean`, accepted by **Comparator on both kernels** (nanoda and Lean).
- 16 round-4 statements in `lean/WIP/Challenge2.lean`, proved in `Round4.lean` and checked verbatim; a tamper test confirms the check rejects altered statements.
- The hypotheses each statement needs are documented in `state/STATEMENTS.md`.

**Centre experiment** (K8 T64 α4, 5 seeds):
- S(Bayes) = 0.00536.
- 89% of it survives independent data and convergence: 2.4× seed noise.
- Evaluation NLL is 0.028 nats above Bayes.

**Development split:**
- Declared variants V8/V9 do worse than Bayes (E ≈ −0.5).
- The Wurgaft et al. hierarchical-Bayes baseline explains about 2% (E = +0.023).

**Pilots:**
- Leave-one-out influence pilot: ρ = 0.14, p = 0.17; the network effect is about 27× the readout prediction.
- SGD timing: the second-stage escape follows log(1/σ₀); the first stage cannot be timed as registered.

**Staged, not registered:** held-out predictions are in `staging/prereg/`, and the GPU runbook is `docs/GPU_RUNBOOK.md`.

---

## 4. What is blocked or waiting for you

| Item | Status | Why / what is needed |
|---|---|---|
| Tier 1 (all-contexts ε on logits of a real model) | BLOCKED | X4/X7: the worst case is about the logit scale on every allowed target. |
| Comparator registration of the Explain/A8 statements | AMENDMENT-REQUEST X-REG (`state/DECISIONS.md`) | `comparator.json` and `lakefile.toml` are protected; a human must edit them. |
| prereg-v1 tag, held-out runs (E9–E19, P4) | BLOCKED(human / GPU) | Needs your signature and a GPU. |
| B3, E7 (round 4) | BLOCKED(human) | Approve and move `staging/prereg/` into `prereg/`, then tag. |
| E8 (attn+MLP GPT, registered LOO) | BLOCKED(gpu) | About 1 800 CPU-hours. |
| T4.2 | BLOCKED(spec) | The statement is under-specified. |
| AMENDMENT-REQUESTS 0–6, Makefile `heldout` target | PENDING-HUMAN | Protected files. |
| Paper author list | `\fxTODO` | You decide. |

---

## 5. How to reproduce

```bash
# Lean (all proofs; A8 chunks take ~3 CPU-hours, use ≤3 parallel processes on 15 GB RAM)
cd lean && PATH=/opt/lean/bin:$PATH lake build
# gates
PATH=/opt/lean/bin:$PATH LITE=1 bash tools/gates/all.sh
# regenerate the A8 certificate data (byte-identical) and seed tables
cd analysis && PYTHONPATH=..:. ../.venv/bin/python x_a8_gen.py 0   # 1..4 for seed tables
# paper
cd analysis && ../.venv/bin/python paper_numbers.py && cd ../paper && latexmk -pdf explain.tex
```

## 6. Integrity notes
- **Post hoc choices.** A4, A5 and parts of A6 were chosen after seeing errors on seed 0, and are disclosed as post hoc. Seeds 1–4 were never used to choose anything.
- **One broken commit.** Commit `1be6147` contained a broken Lean edit, fixed in the next commit (`2312aaa`). History was not rewritten.
- **Untouched.** No protected or frozen file was edited. Runs that other processes created were not deleted. Aristotle and other external provers were not used.
