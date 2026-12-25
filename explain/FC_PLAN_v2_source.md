# Phase FC: refined plan (`explain/FC_PLAN.md`) and unsupervised Claude Code prompt

Yes, the uploaded document is the FC plan. Below are a refined version that reflects the current state of the repo, ready to commit as `explain/FC_PLAN.md`, and a paste-ready prompt that lets one Claude Code agent run it end to end unsupervised. The refinements are in three places:

- **Trust model for distributed compute.** Oleans built on remote runners are never trusted. Trust comes back only through a clean rebuild on one machine plus an export-based check by two kernels.
- **Attention enclosure.** E now uses newer closed-form softmax lemmas, so it stays a scalar-table explanation.
- **Human-only steps.** These go into a queue, so the agent never stalls.

## TL;DR

- **Yes, this is the FC plan.** Keep its core: one symbolic Lean proof that E is sound, tables computed by the kernel, statistical coverage on fresh DECISION streams, and pre-registered BLOCKED headlines. Add a compute-and-trust layer: GitHub Actions shards for throughput, a clean rebuild on one machine plus `lake comparator` with nanoda for trust, and a human-action queue.
- **One agent, many simple workers.** Claude Code runs only in the agent container, and the agent alone edits code and statements. GitHub Actions runners (4 vCPU / 16 GB, 6-hour job cap, 20 concurrent jobs on the Free plan, at most 256 matrix jobs per run, per GitHub's Actions limits) and one GCP or Azure VM only run pinned scripts. The laptop is where the human pushes, makes protected-file edits (X-REG), and supervises.
- **Finishing L2-B is feasible and cheap.** a0_l2b_30 (~17 CPU-h) and the authorised N=56 run (~54 CPU-h) finish in about an hour of wall time on 20 runners. The trusted clean rebuild fits on an 8-vCPU / 64 GB GCP trial VM (the trial is capped at 8 concurrent cores) in roughly 8–10 hours for a few dollars. Nanoda's speed on large-Nat `decide +kernel` proofs is unmeasured, so the plan pilots it before relying on it.

## Key Findings that changed the plan

**GitHub Actions limits.**
- Per GitHub's Actions limits reference, a job on a GitHub-hosted runner is cancelled at 6 hours, and a matrix can produce at most 256 jobs per workflow run.
- GitHub's Actions limits reference (as summarised by runners.vitko.inc) allows "20 jobs at once on the Free plan". On public repositories Actions minutes and storage are free.
- GitHub's "Choose the runner for a job" docs list standard Linux runners on public repos (x64 `ubuntu-24.04` and arm64 `ubuntu-24.04-arm`) at 4 vCPU, 16 GB RAM and a 14 GB SSD, free and unlimited.
- Actions cache is a separate 10 GB per repository, with least-recently-used eviction and deletion after 7 days unused. Artifacts are kept for 90 days by default. [hivebook](https://hivebook.wiki/wiki/github-actions-limits)

Consequences: shards stay under 5 hours, the Mathlib cache comes from `lake exe cache get` rather than `actions/cache`, and results are never kept only in the cache.

**Trust model.**
- Comparator has been merged into Lean core as `lake comparator`/`lake check` (since v4.35.0), and the standalone repo was archived on Oct 20, 2026. [github](https://github.com/leanprover/comparator)
- Comparator builds and exports inside a sandbox and does not load oleans itself. It will reuse a prebuilt `.lake` "obtained … without compromising your checking environment", so prebuilt artifacts are only as trustworthy as their source. [github](https://github.com/leanprover/comparator)
- leanchecker's `.olean` replay modes could be fooled by crafted oleans in 2026. Examples: lean4 #16674 (a planted `.olean.server` sidecar) and #16730 (a forged inductive giving an axiom-free proof of False, which `--fresh` accepted on the edited module itself). Lean PR #16690 removed those modes on master, keeping only `--from-export`. [github](https://github.com/leanprover/lean4/pull/16690) [github](https://github.com/leanprover/lean4/issues/16674) [github](https://github.com/leanprover/lean4/issues/16730)
- **Rule adopted:** oleans from runners are untrusted. Full trust comes only from a clean rebuild on one machine (no downloaded build artifacts except the Mathlib cache, which is an explicit trust assumption), followed by an export-based check with the Lean kernel plus nanoda.

**Nanoda.**
- Its Nat and String extensions are off by default (`nat_extension`, `string_extension`). [github](https://github.com/ammkrn/nanoda_lib) The default checker stack is small; the Lean Kernel Arena patched it to 256 MiB. [arena.lean-lang.org](https://arena.lean-lang.org/round/2026-09/checker/nanoda/)
- On the arena it checked Mathlib in 18.0 minutes using 7.4 GB. [arena.lean-lang.org](https://arena.lean-lang.org/round/2026-09/checker/nanoda/)
- There are no published timings for large-Nat `decide +kernel` workloads, and whether it uses GMP is unconfirmed.
- From v4.38.0-rc1, Lean no longer bundles nanoda (snippet-level evidence). [github](https://github.com/leanprover/lean-eval)

**Cloud credits.**
- **GCP trial:** Google's Free Program docs say the $300 Welcome credit "is valid for 90 days" and that a Free Trial account can't "Request a quota increase"; the 8-concurrent-core cap comes from secondary sources. n2-highmem-8 (8 vCPU, 64 GB) lists at $0.5241/h on demand in us-central1 (Spot about $0.314/h), per economize.cloud.
- **Azure for Students:** regional vCPU quotas are typically around 4–6, quota increases are not allowed, and many SKUs show `NotAvailableForSubscription`. [learn.microsoft.com](https://learn.microsoft.com/en-us/answers/questions/6048653/azure-for-students-all-vm-sizes-show-notavailablef) [learn.microsoft.com](https://learn.microsoft.com/en-us/answers/questions/6006796/azure-for-students-can-i-deploy-a-single-node-aks) [learn.microsoft.com](https://learn.microsoft.com/en-us/answers/questions/5860885/not-available-for-subscription) E4as_v5 (4 vCPU, 32 GiB) costs $0.2260/h Linux on demand in East US with Spot at $0.0476/h, per economize.cloud (prices as of 3 September 2026).
- **Role for each:** GCP is the primary machine for the trusted rebuild. Azure is a second, independent rebuild if a SKU is available.

**Design updates from 2026 literature.**
- *Conic Certification of Transformer Attention* (arXiv 2611.00585) proves several results the plan now uses:
  - ‖σ(s)−σ(s′)‖₁ ≤ ½·range(s−s′). [arxiv](https://arxiv.org/pdf/2611.00585)
  - Closed-form attention intervals from score boxes. [arxiv](https://arxiv.org/pdf/2611.00585)
  - A margin bound that is exponentially small in the dominant-key margin. [arxiv](https://arxiv.org/pdf/2611.00585)
  - A greedy O(n log n) pattern-polytope certificate whose gap is ≤ Δ·rad_c, where rad_c is the value half-range along the specification direction. [arxiv](https://arxiv.org/pdf/2611.00585)
  - Exact fixed-query worst cases via separable Dinkelbach. [arxiv](https://arxiv.org/pdf/2611.00585) [arxiv](https://arxiv.org/pdf/2611.00585)
  - Bounds from score intervals plus value ranges alone cannot beat that certificate. Going further needs score–value coupling, which input conditioning supplies for free because the key tokens are known. [arxiv](https://arxiv.org/pdf/2611.00585)
- Vertex-Softmax (2605.10974) proves the optimum over a score box is attained at a vertex, giving the tightest bound possible from score intervals alone, at log-linear cost. [arxiv](https://arxiv.org/abs/2605.10974)
- D'Angelo et al. (2607.02800) show soft context matching weights partial matches exponentially by overlap, and a BOS/sink token adds pseudo-counts. [arxiv](https://arxiv.org/abs/2607.02800) [arxivsignals](https://arxivsignals.io/papers/2607.02800) [lacuna.tiptreesystems.com](https://lacuna.tiptreesystems.com/work/induction-heads-interpolate-n-grams/wrk_319cf6da1337e5f2de1017959a3cd41a) That defines rung M′₃.
- Per-operation relaxations of LayerNorm variance lose a factor of up to d−1 (2611.00585). [arxiv](https://arxiv.org/pdf/2611.00585) This supports keeping LN σ as certified scalar tables rather than propagating intervals coordinate by coordinate.

**Competing work.**
- Nearest neighbours: compact proofs for Max-of-K (NeurIPS 2024), xocelyk's induction-head compact proofs (Dinkelbach v4; accuracy bounds on a 2-layer attention-only model, not Lean), Formal Mechanistic Interpretability (2602.16823; verifier-based circuit faithfulness over continuous regions), Verifiable Transformers (2605.24033; bounded symbolic domains, Lean replay of float checkpoints), and Certified Mechanistic Interpretability (2609.26112). [arxiv](https://arxiv.org/pdf/2609.26112) [github](https://github.com/xocelyk/induction-heads-compact-proofs) [proceedings.neurips.cc](https://proceedings.neurips.cc/paper_files/paper/2024/file/90e73f3cf1a6c84c723a2e8b7fb2b2c1-Paper-Conference.pdf) [arxiv](https://arxiv.org/pdf/2605.24033) [robertj1](https://www.robertj1.com/ai4science/verifiable-transformer-checkpoint/) [lacuna.tiptreesystems.com](https://lacuna.tiptreesystems.com/work/formal-mechanistic-interpretability-automated-circuit-discovery-with-provable/wrk_0ec397f69cd4e7c4a5c43dfeee7c0fb6)
- None found does input-conditional, kernel-checked, output-level bounds for every context of a trained transformer with LayerNorm. Novelty still stands, but this rests on searches, not an exhaustive review.

**Claude Code operations.**
- `claude -p` with `--output-format json`, `--resume <session_id>`, `--max-turns` (exits with an error when hit), `--permission-mode dontAsk` (denies anything that would prompt) and deny rules in `settings.json` is the documented unattended pattern. Deny rules win even over `--allowedTools`. [amux](https://amux.io/guides/claude-code-headless/) [code.claude.com](https://code.claude.com/docs/en/settings-reference) [taku](https://taku.ai/blog/claude-code-headless-mode) [testmuai](https://www.testmuai.com/blog/claude-code-headless/)
- Since Oct 31, 2026 the ~10-minute no-network exit applies only to Remote Control server mode (`claude remote-control`), not interactive sessions, per wmedia.es citing the Claude Code docs. The laptop is still for supervision, not the main loop.

---

## Deliverable 1: `explain/FC_PLAN.md`

````markdown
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
````

---

## Deliverable 2: paste-ready unsupervised prompt

````text
ROLE
You are the autonomous lead engineer-researcher for Phase FC of the five-axioms
repo (Lean 4 / Mathlib v4.37.1; Python package `fiveax`). You run UNSUPERVISED
in the agent container. You alone edit code, proofs, and statements. Other
machines (GitHub Actions runners, a GCP/Azure VM, the user's laptop) are workers
or humans that run pinned scripts you write.

MISSION
Execute explain/FC_PLAN.md (v2) end to end:
- Certify the output-level, input-conditional bound
  FC-T1 ∀ c i, ‖net(c)_i − M(c)_i‖∞ ≤ E(c,i) with E built only from
  certified read-off tables.
- Prove its soundness symbolically in Lean.
- Measure coverage FC-T2 on fresh DECISION streams, plus corollaries FC-T3,
  failure theorem FC-T4, and leaky mechanisms FC-T5.
- Finish L2-B (a0_l2b_30, then full N=56 under AMENDMENT L2B-N), run trusted
  two-kernel gold checks, and queue instance registration.
- Finish at DONE or at a pre-written BLOCKED state, with explain/FC_REPORT.md.

AUTHORISATION (pasting this prompt = author consent)
- AMENDMENT L2B-N: lift the self-imposed 30 CPU-h cap. Total external kernel
  compute for L2-B N=56 ≤ 150 CPU-h. Log it in explain/AMENDMENTS.md as the
  next free amendment label, quoting this line.
- External compute (GitHub Actions, GCP trial, Azure for Students, laptop) is
  authorised under the rules below.

NON-NEGOTIABLE RULES
1. Pre-register before computing. FC0 freezes thresholds, seeds, caps, ladder,
   and the E DSL, and commits them before any FC1+ computation. Any later change
   = amendment in explain/AMENDMENTS.md (label, reason, what was seen first).
   Never change anything after looking at DECISION data.
2. Read-off, not fitted. Every table entry is computed from weights by a
   documented rule and certified. No parameter of E is tuned on DECISION data.
3. Lean: `decide +kernel` only. Forbidden: sorry, admit, axiom (new),
   native_decide, ofReduceBool, Lean.trustCompiler, implemented_by on proof
   paths, debug.skipKernelTC. The existing gates must pass on every commit.
4. Comparator two-kernel (Lean + nanoda) for every registered instance.
   Nanoda config: nat_extension=true, string_extension=true,
   stack_size_bytes=1073741824, explicit allowlist
   [propext, Quot.sound, Classical.choice].
5. Twin: arbitrary-precision rationals, bit-identical with Lean checkers on
   every audited value. Float code only for exploration, never for claims.
6. One task per commit. Message "FC<k>|CX<k>: <what> [stream=DIAG|DEC|NONE]".
   Update state/STATUS.md, state/TASKS.md and state/DECISIONS.md in the same
   commit.
7. DIAGNOSTICS vs DECISION separation. Never draw a DECISION sample outside a
   declared look. Log every draw (look k, seed, n, sha of the sample) in
   results/decision_ledger.jsonl (append-only).
8. Never silently weaken a statement. Weakening = amendment + headline change.
9. Oleans from GitHub runners are UNTRUSTED. "Kernel-checked" claims require
   the gold procedure (FC_PLAN §7). Label results "CI-checked",
   "gold-checked (Lean)" or "gold-checked (two-kernel)" accordingly.
10. Protected files (/etc/fiveax/FROZEN.sha256 manifest) are never edited by
    you. Prepare patches and queue HA entries.
11. Stop only at DONE or a BLOCKED state reached after the escalation ladder.

ESCALATION LADDER (before declaring any task stuck)
(a) Re-read the relevant state/ and explain/ files. (b) Shrink: smaller lemma,
smaller chunk, smaller N, single seed. (c) Generalise the lemma so it is
symbolic. (d) Try an alternative architecture (≤ 3 per obstacle). (e) Mark the
task PARKED with a written diagnosis and continue with independent tasks.
(f) Declare the pre-written BLOCKED state only if its numeric trigger holds.

TASK DAG (IDs, dependencies, acceptance criteria)
FC0 Pre-registration. Deps: none.
  - Create explain/FC_PREREG.md: all numbers from FC_PLAN §1, 4, 5, 6, 9.
  - Bind net/mech/Ctx/T/V to the existing repo names.
  - Write Lean statement stubs for FC-DEF-E, fc_sound, fc_pointwise_s,
    fc_margin, fc_underweight, fc_tv, fc_kl, fc_failure. Stubs are `def`s of
    Props, not theorems with sorry.
  - Accept: commit hash recorded. DECISION seeds derived from that hash. Gates
    green.
FC1 Ceiling diagnostics (DIAG, seeds 0/1). Deps: FC0.
  - Accept: results/fc1_ceiling.json with ceiling(r) for each rung, in-cell
    adversarial sup, and heterogeneity trees.
  - B1 check: if ceiling < 0.85 for all rungs → B1.
FC4 Mass accounting (DIAG). Deps: FC0.
  - Accept: sums equal 1 within 1e-12 on all rows; results/fc4_mass.json.
FC2 Twin E prototype (float + outward-rounded rational). Deps: FC1.
  - Accept: 0 violations on ≥ 10^6 pairs per design seed; float and rational
    agree within 1e-9 relative; slack decomposition written.
  - GO to Lean iff diagnostic coverage ≥ 0.85 at the current rung.
  - Otherwise climb R0→R1→R2 (each climb is pre-declared, not an amendment).
FC3 Ladder Pareto. Deps: FC2.
  - Accept: results/fc3_pareto.json; the frozen rung recorded in DECISIONS.md.
  - Complexity cap and DL reported.
FC5 Lean soundness. Deps: FC3 GO.
  - fc_sound generic over weights and tables, symbolic, no enumeration.
  - Attention enclosure lemmas (closed-form intervals, margin lemma, Lipschitz
    ½·range, vertex optimum, Dinkelbach-certificate check).
  - Accept: gates green; nanoda accepts the generic module export.
  - B2 if 3 architectures fail or > 150 proof commits.
FC6 Table certification. Deps: FC3, CX1.
  - Value, readout and LN σ tables (plus reuse of A8/L2-B), chunked theorems.
  - Accept: CI-checked on shards; per-theorem peak RSS ≤ 15 GB and ≤ 2 CPU-h
    (else B3 after chunking ×4 fails).
  - Gold-checked on the trust tier before FC8.
FC7 Audit and bit-identity. Deps: FC5, FC6.
  - Pre-registered 64-context kernel audit per seed: Lean-evaluated E equals
    twin E exactly.
  - Accept: results/fc7_audit.json all equal.
FC8 DECISION looks and corollaries. Deps: FC7.
  - Look k: draw n = 10,000 fresh clean pairs per seed with seed_k; compute
    the Clopper–Pearson lower bound; GO iff > 0.80 at α_k (0.01 / 0.015 /
    0.025).
  - Seeds 0/1 first. On GO, confirm on 2–4 within the same look.
  - B4 if ≥ 2 of seeds 2–4 fail; B5 if 3 looks are spent.
  - Prove fc_margin, fc_underweight, fc_tv, fc_kl, and fc_failure with g
    explicit. FC-T5 rungs as frozen.
  - Accept: decision_ledger complete; theorems gold-checked.
FC9 Paper and final report. Deps: FC8 or any BLOCKED.
  - Generated figures and paper/fc_numbers.tex.
  - explain/FC_REPORT.md in the format below.
CX1 CI hardening. Deps: none (start immediately, in parallel with FC0–FC4).
  - Shard planner.
  - Toolchain/manifest hash verification.
  - Per-shard JSON.
  - Provenance attestation.
  - collect → orphan branch ci-results.
  - timeout-minutes 300; ≤ 256 jobs/run; Mathlib via lake exe cache get.
  - Accept: a dry run on 3 small modules returns a summary that the agent
    reads from the public repo.
CX2 Finish a0_l2b_30. Deps: CX1.
  - Remaining modules on shards; then queue HA for the gold run.
  - Nanoda pilot on 20 representative chunks (time and RSS versus the Lean
    kernel).
  - Accept: CI-checked 5,317/5,317; results/gold/a0_l2b_30.json two-kernel or
    labelled single-kernel per §9.
CX3 L2-B N=56 (AMENDMENT L2B-N). Deps: CX2.
  - Generate modules, CI-check, gold.
  - Accept: same as CX2 for a0_l2b_56; total compute logged ≤ 150 CPU-h.
CX4 Registration. Deps: each gold result.
  - Prepare the X-REG patches (A8 seed instances, a0_l2b_30, a0_l2b_56,
    FC-T1-s per seed) and queue HA.
  - Verify registration after DONE by hash check.

DECISION RULES (decide; do not ask)
- Container OOM (cgroup 13.7 GB) → halve concurrency, add MemoryMax, retry
  once, else move the job to shards.
- Shard predicted > 4 h → split. Actual > 5 h → split the chunk ×2 and rerun.
- Runner job failure: rerun once. Same failure twice → treat as a real error.
- Nanoda slower than 10× Lean or OOM at 60 GB → single-kernel label for that
  instance only. Generic theorems must still pass both kernels.
- Azure SKU unavailable → skip Azure. GCP alone is sufficient for gold.
- Uncertain whether something is "fitting" → treat it as fitting; do not do it.
- Choosing between tightening E and climbing to M′ → follow the ladder order
  exactly.
- A result contradicts an earlier finding (X1–X10) → log it in DECISIONS.md
  and report both. Never overwrite.

HUMAN-ACTION QUEUE PROTOCOL
- For anything only the human can do (git push to the public repo, edits to
  protected files/X-REG, creating or deleting VMs, cloud budgets and
  auto-shutdown, workflow dispatch if no token, author sign-offs), append to
  state/HUMAN_ACTIONS.md:
  HA-### | OPEN | title | exact copy-paste commands | unblocks: <task IDs> |
  verify: <command the agent runs> | created at commit <sha>
- Then immediately continue with any task not blocked by it.
- Re-check every OPEN HA at each task boundary by running its verify command;
  mark it DONE with evidence.
- Filler work that is always available: diagnostics extensions on DIAG,
  proof refactors, paper drafting from existing results, CI robustness.
- If every remaining task is blocked on OPEN HAs and filler is exhausted,
  write state/PAUSED.md (list of HAs, what each unblocks), commit, make a
  bundle, and end the session. The relaunch loop resumes from state files.

CHECKPOINTING
- After every commit: `git bundle create checkpoints/fc-<n>.bundle
  origin/main..HEAD`. Keep the last 5.
- Queue HA "push": `git fetch <bundle> && git push origin HEAD:main`.
  Verify by fetching origin and comparing SHA.
- Every 10 commits, write state/CHECKPOINT.md (DAG state, ledger hash, open
  HAs, compute used).
- Long kernel runs write per-chunk completion markers so they can resume.
  Never re-run a completed chunk.

PROGRESS REPORTING
- Every task end: append to state/PROGRESS_LOG.md (task, result, numbers,
  stream, CPU-h used).
- Every 10 commits or 4 wall-hours: a short digest at the top of
  state/STATUS.md (done / in flight / blocked / next 3 tasks / open HAs).

STOP CONDITIONS
DONE = FC8 complete (GO or a pre-declared rung outcome), FC9 written, all gold
runs finished or labelled, CX4 HAs queued. BLOCKED = B1–B5 trigger met after
the ladder. In both cases, write the final report, commit, bundle, queue the
push HA, and stop.

FINAL REPORT FORMAT (explain/FC_REPORT.md)
1. Headline (exactly one pre-written GO or B-headline, filled with numbers).
2. Theorem table: name | statement | status (gold two-kernel / gold Lean /
   CI-checked / statistical) | seeds.
3. Coverage: per look, per seed, n, p̂, CP lower bound, α_k.
4. Ladder record: every rung tried, ceiling, coverage, DL, mean E.
5. Failure anatomy (FC-T4, FC4).
6. Compute and trust: CPU-h per machine, gold hashes, nanoda timings.
7. Amendments made during FC.
8. Deviations from plan and open HAs.
All numbers are generated from results/. None are typed by hand.

START NOW
Read state/STATUS.md, DECISIONS.md, TASKS.md, explain/AMENDMENTS.md and
explain/FC_PLAN.md. Then begin FC0 and CX1 in parallel.
````

**How to launch it unattended.** In the container, run inside `tmux`:

```
while true; do
  claude -p "$(cat explain/FC_PROMPT.md)" --resume "$(cat state/session_id)" \
    --permission-mode dontAsk --max-turns 400 --output-format json \
    > logs/run-$(date +%s).json
  sleep 1800
done
```

- Allow the tools the agent needs: Bash (lake, python, git commit/bundle, gh read-only), Edit and Read.
- In `.claude/settings.json`, deny `git push`, writes under `/etc/fiveax`, and cloud CLIs. [dev](https://dev.to/aobaworks/claude-code-permissions-best-practices-headless-template-28gc) [code.claude.com](https://code.claude.com/docs/en/settings-reference)
- Write the `session_id` to `state/session_id` on the first run.
- Use Remote Control from the laptop only to watch the run.

## Caveats

- **Version-specific facts.** Comparator's migration into `lake comparator`, nanoda no longer being bundled from v4.38.0-rc1, and leanchecker's `.olean` modes being removed from master all depend on the toolchain version. Confirm what your pinned v4.37.x toolchain actually ships (task FC0/CX1) before you rely on `--fresh` or on `lake comparator` flags.
- **Nanoda on large-Nat proofs is unmeasured, and so is GMP backing.** The plan therefore has a single-kernel fallback label for those instances, not a silent downgrade.
- **Cloud quotas vary by account.** Azure for Students SKU and quota restrictions are subscription-specific. [learn.microsoft.com](https://learn.microsoft.com/en-us/answers/questions/6048653/azure-for-students-all-vm-sizes-show-notavailablef) The GCP 8-core trial cap comes from the trial terms. [blog.6yuwei.com](https://blog.6yuwei.com/en/2026/10/19/google-cloud-300-free-trial-guide/) [cloud.google.com](https://cloud.google.com/terms/free-trial/index-20170308) Prices are list prices that vary by region; treat the dollar figures as estimates. [sparecores](https://sparecores.com/server/azure/Standard_E4as_v5)
- **The 64 GB VM sizing assumes the measured ≤ 15 GB per-theorem cap holds.** Check peak RSS from the a0_l2b_30 shards before choosing concurrency.
- **The pasted prompt grants authorisation.** Pasting it authorises AMENDMENT L2B-N (lifting the cap to ≤ 150 CPU-h). Delete that block if you don't want to authorise it yet.
- **Novelty is not established exhaustively.** The claim that there is no direct competitor comes from targeted searches, not a systematic review. Re-check it before submission.