# Phase FC: Output-level certification of the trained circuit (plan v2)

Status: PLAN (pre-registration happens in FC0; nothing below is a result).
Supersedes: the uploaded FC plan v1 (preserved verbatim as explain/FC_PLAN_v1.md).

## 0. Thesis
X9 (pre-registered NO-GO) ruled out only one theorem shape: a uniform ε per φ-cell
(oracle: no sound per-cell constant ≤ 0.5 covers > 16.3% of clean pairs). FC
replaces it with an input-conditional certificate:

  FC-T1  ∀ c i,  ‖net(c)_i − M(c)_i‖∞ ≤ E(c,i)

E is an explicit computable function built ONLY from certified atom-keyed
read-off tables. Soundness of E is ONE symbolic Lean proof (no enumeration). The
kernel computes only the tables. E is evaluated per context in a bit-identical
Python twin, with a kernel audit on a pre-registered sample. Because E is capped
in complexity and its description length is reported, E is an explanation, not
a disguised forward pass.

## 1. Definitions
- Atoms (certified, read-off, never fitted):
  A8 λ table (layer-1 leak per atom key); L2-B pair score intervals [s_lo, s_hi];
  NEW value table (directional value of key token along each logit-difference
  direction, through LN2 and W_O); NEW readout table (unembedding rows through
  LN_f, per token pair); LN σ tables (certified lower/upper bounds on LN2 and LN_f
  σ per atom class). Every table entry is a rational with a kernel-checked
  certificate.
- E(c,i): composition of table lookups and these scalar primitives only:
  min/max/+/−/×/÷, exp/log via certified rational enclosures, sort over ≤ T keys.
- Complexity cap (frozen in FC0): evaluation ≤ 64·T² scalar ops per context;
  no d_model-dimensional operation at evaluation time; table entries ≤ 0.25 ×
  number of model parameters.
- Description length DL(E) = bits(tables) + bits(E evaluator in the fixed DSL
  fiveax/fc/dsl.py). Reported for every rung alongside DL(weights) and
  DL(forward-pass evaluator).
- Clean pair: (c,i) where the target is defined by the existing clean-pair
  predicate (X9 definition, unchanged).
- ψ(c,i) = (N_c(x_i), max λ over matched keys, Σ λ over matched keys, position
  class, LN2 σ, LN_f σ).

## 2. Theorem statements (Lean-style; FC prefix avoids label collisions)
Bind `net`, `mech`, `Ctx`, `T`, `V` to the repo's existing definitions in FC0;
do not redefine them.

```lean
namespace FiveAx.FC
structure Tables where
  lam      : AtomKey → ℚ
  sLo sHi  : PairKey → ℚ
  vLo vHi  : ValKey  → ℚ
  ro       : ReadKey → ℚ
  σ2Lo σFLo σ2Hi σFHi : LNKey → ℚ
def E (tb : Tables) (c : Ctx) (i : Fin T) : ℚ := ...            -- FC-DEF-E
def TablesCertified (w : Weights) (tb : Tables) : Prop := ...   -- per-entry facts
theorem fc_sound (w) (tb) (h : TablesCertified w tb) :
  ∀ c i, ‖net w c i - mech w c i‖∞ ≤ E tb c i                   -- FC-T1-generic (symbolic)
theorem fc_tables_s : TablesCertified w_s tb_s                  -- FC-TAB-s, chunked, decide +kernel
theorem fc_pointwise_s : ∀ c i, ‖net w_s c i - mech w_s c i‖∞ ≤ E tb_s c i  -- FC-T1-s
theorem fc_margin (h : 2 * E tb c i < gap (mech w c i)) :
  argmax (net w c i) = argmax (mech w c i)                      -- FC-T3a
theorem fc_underweight :  -- mech log-odds ≤ Bayes − u(c,i) (existing exact lemma) ⇒
  logodds (net w c i) ≤ bayesLogOdds c i - u c i + 2 * E tb c i  -- FC-T3b
theorem fc_tv : tv (softmax (net w c i)) (softmax (mech w c i)) ≤ E tb c i / 2  -- FC-T3c
theorem fc_kl : kl (softmax (net w c i)) (softmax (mech w c i)) ≤ 2 * E tb c i  -- FC-T3d (via existing transfer lemmas; Hellinger likewise)
theorem fc_failure : E tb c i ≤ g (ψ c i)                       -- FC-T4, g explicit
end FiveAx.FC
```
- FC-T2 (statistical, not a Lean theorem): P_{A0}[E ≤ 0.5 | clean] ≥ 0.80.
  Exact one-sided Clopper–Pearson on fresh DECISION samples. Exact rational
  masses for i ≤ i₀ via Pólya-urn prefix enumeration in the twin (i₀ frozen in
  FC0 as the largest i whose enumeration takes ≤ 2 CPU-h).
- FC-T5: leaky mechanisms M′₁ (actual layer-1 attention atoms), M′₂ (+ matched-key
  leak channel), M′₃ (+ soft partial-match channel weighted by overlap and a sink
  pseudo-count channel, after D'Angelo et al. 2607.02800). [arxiv](https://arxiv.org/pdf/2607.02800) [lacuna.tiptreesystems.com](https://lacuna.tiptreesystems.com/work/induction-heads-interpolate-n-grams/wrk_319cf6da1337e5f2de1017959a3cd41a) Each rung restates
  FC-T1 with M′ in place of M.
- FC-T6: exact δ via urn branch-and-bound. Appendix only; never headlined.

## 3. Proof architecture (for fc_sound)
1. Key/query residual enclosure: layer-1 output at each position = intended
   token embedding + leak, with leak mass ≤ λ (A8) and leak direction enclosed by
   the actual context tokens at the leaked positions (input-conditional).
2. Pair score intervals: L2-B tables give [s_lo, s_hi] per (query atom, key atom).
   Optional R1 tightening: query-shared difference intervals d_jk = s_j − s_k,
   which cancel the common query term. [arxiv](https://arxiv.org/pdf/2609.26112)
3. Attention row enclosure, cheapest first, take the min:
   (a) closed-form intervals a_j^lo = (1+Σ_{l≠j} e^{s_l^hi − s_j^lo})^{-1}, etc.;
   (b) margin lemma ‖σ(s) − e_{j*}‖₁ ≤ 2(n−1)e^{−γ}/(1+(n−1)e^{−γ}); [arxiv](https://arxiv.org/pdf/2611.00585)
   (c) Vertex-Softmax directional optimum with fixed per-key values (sort, n+1
       vertices); [arxiv](https://arxiv.org/pdf/2611.00585)
   (d) token-coupled Dinkelbach minima (xocelyk v4 style) where keys share tokens. [github](https://github.com/xocelyk/induction-heads-compact-proofs)
   Lipschitz lemma: ‖σ(s)−σ(s′)‖₁ ≤ ½ range(s−s′). [arxiv](https://arxiv.org/pdf/2611.00585)
4. Value mixture → LN_f → logits: existing LN perturbation lemmas with LN σ
   tables. Readout through the readout table along logit-difference directions.
5. Compare with exact mechLogit (existing). The sum of slack terms equals E by
   definition, so the proof is the chain of inequalities, once, symbolically.
Lean rule: every lemma is generic over weights and tables. Only fc_tables_s
touches numbers.

## 4. Diagnostics first (DIAGNOSTICS stream only; seeds 0/1 for design)
- FC1 Ceiling: true-error CDF of ‖net−M‖∞ on clean pairs; in-cell adversarial sup
  (existing D1–D6 attack harness); heterogeneity trees on candidate features
  (ψ components, N_c, query λ, matched-key λ, position, seed). ceiling(r) =
  P[true error ≤ 0.5] for rung r. GO-to-FC2 iff ceiling ≥ 0.85 for some rung.
- FC2 Twin prototype of E: float version plus outward-rounded rational version.
  Slack decomposition by term (leak, score, attention, value, LN, readout).
  Requirements: zero violations E < true error on ≥ 10^6 diagnostic pairs per
  seed (any violation = bug, stop and fix); float and rational agree within
  1e-9 relative. GO to Lean iff diagnostic coverage ≥ 0.85 (target 0.80 + 0.05).
- FC3 Mechanism ladder Pareto: (DL(E), coverage, mean E) for M, M′₁, M′₂, M′₃;
  plot error against description length; mark the rung frozen for DECISION.
- FC4 Mass accounting: per layer-2 row, attention mass split into matched-key,
  leak, partial-match, sink, other. Must sum to 1 within 1e-12. Reported per
  position class.

## 5. Ladder (pre-declared order; each rung runs only if the previous one misses)
R0 = M + basic E (3a+3b) → R1 = M + tightened E (3c, 3d, difference intervals)
→ R2 = M′ (M′₁→M′₂→M′₃) → R3 = coverage curve at ε = 0.75 (descriptive; no GO
language). Every attempt is reported, including failures.

## 6. Statistics protocol
- X9 spent the old decision stream. New DECISION seeds: seed_k =
  SHA-256(prereg_commit_sha ‖ "FC-look" ‖ k), k = 1..3.
- ≤ 3 looks with α₁ = 0.01, α₂ = 0.015, α₃ = 0.025 (total 0.05). A look is
  consumed when any DECISION sample is drawn.
- Per look: n = 10,000 fresh clean pairs per seed from A0. GO iff one-sided
  Clopper–Pearson lower bound > 0.80 at α_k.
- Thresholds tuned on diagnostics (e.g. i₀, cap constants inside the frozen
  limits) use Thresholdout on a reusable holdout (threshold 0.02, noise
  σ = 0.01, budget 50 queries, frozen in FC0).
- Cross-seed: freeze the entire procedure on seeds 0/1. Confirm once on seeds
  2–4 at the same look. Seed 2's known anomaly (N ≤ 1 with low LN_f σ) is
  pre-declared.
- Kernel audit: 64 contexts per seed chosen by the DECISION seed. Lean evaluates
  E and the twin must match bit-for-bit (rational equality).

## 7. Compute plan
| Machine | Role | Memory rule | Trust |
|---|---|---|---|
| Agent container (2–4 cores, 13.7 GB cgroup) | orchestration, twin, diagnostics, symbolic Lean, small kernel runs | ≤ 2 concurrent lake jobs, each under `prlimit`/`systemd-run -p MemoryMax=5G` | development only |
| GitHub Actions (public repo; 4 vCPU/16 GB; ≤ 20 concurrent; ≤ 256 jobs/run; 6 h/job) | bulk kernel shards for L2-B and FC tables; early failure detection | jobs per runner = floor(14 GB / measured peak RSS), max 3 | throughput tier: oleans UNTRUSTED |
| GCP trial VM n2-highmem-8 (8 vCPU/64 GB; trial ≤ 8 cores) [cloud.google.com](https://cloud.google.com/terms/free-trial/index-20170308) [spendark](https://spendark.com/instances/n2-highmem-8/) | trusted clean rebuild + export + Lean kernel + nanoda + Comparator | 7 lake jobs × ≤ 8 GB | trust tier (primary) |
| Azure Students VM, e.g. E4as_v5 (4 vCPU/32 GiB) if SKU available [sparecores](https://sparecores.com/server/azure/Standard_E4as_v5) | second independent clean rebuild | 3 jobs × ≤ 9 GB | trust tier (secondary) |
| User laptop | git push, protected-file edits (X-REG), Remote Control supervision, optional nanoda replay | n/a | human root of trust |

Sharding: `scripts/ci/plan_shards.py` reads the module DAG (`lake` graph),
builds a base job for the shared modules, then packs leaf modules into ≤ 256
shards of ≤ 4 h predicted wall time (from measured per-module CPU-h; 25%
headroom). Each shard job:
1. Run `elan` from `lean-toolchain` and `lake exe cache get` (Mathlib v4.37.1,
   `MATHLIB_CACHE_GET_URL` per lean-action ≥ v1.7.0).
2. Verify the toolchain: `sha256sum` of `lean`, `leanchecker`, `lake` against
   `ci/TOOLCHAIN.sha256`, and the `lake-manifest.json` Mathlib rev against
   `ci/MANIFEST.lock`. Abort on mismatch.
3. Restore the base artifact, then `lake build <modules>` under `/usr/bin/time -v`.
4. Emit `shard_<k>.json`: modules, theorem names, olean sha256, wall, CPU,
   peak RSS, exit codes, toolchain hashes, commit SHA.
5. Attest with `actions/attest-build-provenance`. [github](https://github.blog/changelog/2024-05-02-artifact-attestations-public-beta/) [docs.github.com](https://docs.github.com/actions/security-guides/using-artifact-attestations-to-establish-provenance-for-builds)
A final `collect` job merges the shard JSONs and commits
`ci-results/<run_id>/summary.json` to the orphan branch `ci-results` (never
main). The agent reads it from the public repo. `timeout-minutes: 300`.
`concurrency` group per commit.

Trust restoration (required before any "kernel-checked" claim in the paper):
the trust-tier VM runs `scripts/vm/gold.sh <commit>`:
1. Fresh clone at the commit; verify toolchain hashes.
2. `LAKE_ARTIFACT_CACHE=false`; only the Mathlib cache is fetched (documented
   trust assumption).
3. Full `lake build` of the target theorems.
4. `lake comparator` (two kernels: Lean + nanoda with nat_extension=true,
   string_extension=true, stack_size_bytes=1 GiB, explicit axiom allowlist
   propext/Quot.sound/Classical.choice).
5. Protected-file hash check against /etc/fiveax/FROZEN.sha256.
6. Write `results/gold/<target>.json`.
7. `shutdown -h now`.
If leanchecker's .olean modes exist in the pinned toolchain, `--fresh` may run
as an extra check on top-level consumer modules only (lean4 #16730).

Budget and shutdown: VM scripts arm `shutdown -h +<cap_minutes>` at start.
Cloud-side auto-shutdown or max-run-duration and budget alerts are set by the
human (HA queue). Expected cost: N=56 gold rebuild ≈ 54 CPU-h / 7 jobs ≈ 8–10 h
≈ $5 on GCP n2-highmem-8; [economize](https://www.economize.cloud/resources/gcp/pricing/compute-engine/n2-highmem-8/) nanoda replay time to be measured (CX2 pilot).

## 8. L2-B completion (folded in)
- CX2: finish a0_l2b_30 (5,317 theorems / 345 modules / ~17 CPU-h) on GitHub
  shards, then gold rebuild + Comparator two-kernel on the trust tier.
- CX3: AMENDMENT L2B-N lifts the self-imposed 30 CPU-h cap (author
  authorisation recorded in AMENDMENTS.md). Run full N=56 (~54 CPU-h) on shards
  → gold → nanoda.
- CX4: register instances with Comparator/X-REG after each gold run (human
  action for protected files): A8 seed instances, a0_l2b_30, a0_l2b_56, later
  FC-T1-s per seed.

## 9. Lean engineering
`decide +kernel` only. Kronecker/big-Nat packing (~145× measured). Chunk into
small theorems; cap leaf memory (≤ 15 GB peak, ≤ 2 CPU-h each, measured). The
kernel CHECKS B&B trees, dual certificates and sign certificates; it never
searches. No toolchain bump during FC (a bump requires an amendment and full
re-gold). Nanoda pilot before relying on it: if nanoda takes > 10× the Lean
kernel's time or OOMs at 60 GB on any instance, that instance is reported as
"Lean-kernel-checked (single kernel)". Generic theorems must still pass both
kernels.

## 10. Human-only action queue
state/HUMAN_ACTIONS.md. Entries look like HA-### | OPEN/DONE | what | exact
commands | unblocks | how the agent verifies. Examples: push bundles; X-REG
edits to protected files; creating VMs, budgets and auto-shutdown; triggering
workflows if the agent lacks a token; signing off amendments that need the
author.

## 11. BLOCKED states with pre-written headlines
- B1 (ceiling < 0.85 on all rungs): "Even the true error of the best mechanism
  exceeds 0.5 on more than 15% of clean pairs; no sound E can reach the 80%
  target. We report the ceiling curve and the ε=0.75 coverage curve."
- B2 (Lean soundness effort cap: 3 failed proof architectures or > 150 proof
  commits on fc_sound): "The twin bound E is empirically sound (0 violations in
  N pairs) but its soundness proof was not completed in Lean within the
  pre-registered effort cap."
- B3 (kernel resources > 15 GB or > 2 CPU-h per theorem after chunking): "The
  soundness proof is kernel-checked generically; table certification for seed s
  exceeded the pre-registered resource cap."
- B4 (confirmation fails on ≥ 2 of seeds 2–4): "FC holds on the design seeds but
  failed pre-registered cross-seed confirmation."
- B5 (all 3 looks spent without GO): "Coverage target not met at α=0.05 after
  three pre-registered looks; point estimates reported."
Every attempt, look and failure goes into explain/FC_REPORT.md.

## 12. Paper integration
New sections: §FC Input-conditional certification; §FC.1 Atoms and E;
§FC.2 Soundness (Lean); §FC.3 Coverage (statistics); §FC.4 Failure anatomy
(FC-T4, FC4); §FC.5 Leaky mechanisms; appendix: compute and trust model.
Figures from `fiveax.paper.fc_figures` reading results/*.json only: true-error
vs E scatter; coverage-vs-ε curves per rung; Pareto DL vs error; slack
decomposition stacked bars; mass accounting. `paper/fc_numbers.tex` is
generated, never hand-edited.

## 13. Subjective odds (author, unchanged)
FC-T1 soundness 85–90%; FC-T1+FC-T2 GO with M 35–50%; ≥ 1 main-track outcome ~70%.
