# GPU runbook (E-H). Nothing here has been run on held-out conditions.

## 0. Preconditions (in order)
1. The author ratifies the decisions in docs/FINAL_CPU_REPORT.md, picks the plan, and sets m_bayes.
2. Move `staging/prereg/*` into `prereg/` (the predictions and their MANIFEST). Update `prereg/MANIFEST.sha256`, commit, and tag `prereg-v1`
   (**the author tags, never the agent**).
3. `make prereg-verify` must print `OK prereg`.
4. On the GPU machine, repeat the determinism check: `make doctor` (E0: 20-step bitwise reproducibility) with `device: cuda` in a copy of
   `configs/calib/calib16k-0.yaml`, plus the empty-deletion CRN check (`configs/loo/crn-empty-0.yaml` with `device: cuda`).
   The final weights must equal the base run's bitwise. If CUDA is non-deterministic, set
   `CUBLAS_WORKSPACE_CONFIG=:4096:8` and `torch.use_deterministic_algorithms(True)`. If it still differs, stop: the LOO arm needs CRN.

5. **Fix the thread count.** On CPU, final weights differ bitwise between 1 and 4 intra-op threads (measured 2026-12-22). Every run
   must set `FIVEAX_THREADS` (recorded in env.json), and a LOO base and its deletions must share it. On a shared CPU box, oversubscribed
   OpenMP threads made SGD steps 31× slower (1.24 s vs 0.04 s), so use `FIVEAX_THREADS=1` with one process per core.

## 1. One command for the held-out grid
`bash tools/heldout.sh` (requested as `make heldout`; see AMENDMENT-REQUEST in DECISIONS.md: the Makefile is frozen). It runs
`tools/gates/prereg.sh` first and **refuses** unless prereg-v1 exists and verifies; `fiveax.run` also refuses `split: test` without it.
Parallelism: `JOBS=<n> bash tools/heldout.sh`. Configs: `python tools/make_heldout_configs.py` writes 380 files to `configs/heldout/`:
12 conditions × 3 architectures × 10 seeds, plus init_small/init_large × attn × 10 seeds (SGD timing arm). Set `device: cuda` with sed before running.

## 2. Run counts and cost
CPU s/step measured on this machine (1 thread, 4-core box under load; AdamW, batch 64 × 64 tokens):
attn 0.061 (median of 10 converged runs, including monitoring) / 0.086 (micro-benchmark); attn+MLP 0.167; 4-layer GPT (d 448, 9.7 M params) 5.40.
Steps per run: the convergence rule stopped centre and dev runs at 5 000–7 000 steps (cap 30 000). Budget below assumes 10 000.

| Arm | Runs | CPU hours (10k steps) | GPU hours, assumed A100 s/step | Status |
|---|---|---|---|---|
| Held-out, attn | 120 + 20 SGD | 140 × 10k × 0.061 s ≈ 24 h | 3 ms → 1.2 h | BLOCKED(prereg) — CPU-feasible after the tag |
| Held-out, attn+MLP | 120 | 120 × 10k × 0.167 s ≈ 56 h | 3 ms → 1.0 h | BLOCKED(gpu) |
| Held-out, 4-layer GPT | 120 | 120 × 10k × 5.4 s ≈ 1 800 h | 10 ms → 3.3 h | BLOCKED(gpu) |
| E10 LOO (attn), ≥200 docs × ≥30 seeds | 6 000 deletions + 30 bases | ≈ 1 000 h | 3 ms → 50 h (≈ 5 h with 10 runs per GPU) | BLOCKED(gpu) |
| E10 LOO, attn+MLP / GPT | same | — | 50 h / 170 h | BLOCKED(gpu), optional |

The GPU s/step values are **assumptions** (small models are kernel-launch bound). Replace them with the E0 measurement before booking.
Add about 20% for monitoring evaluation.

## 3. Exact commands
```
python tools/make_heldout_configs.py && sed -i 's/device: cpu/device: cuda/' configs/heldout/*.yaml
make prereg-verify && JOBS=8 bash tools/heldout.sh
python tools/make_loo_configs.py --docs 200 --seeds 30 --split test   # to be written after the tag; the pilot generator is in configs/loo
cd analysis && PYTHONPATH=..:. python e_f.py --final                   # PLAN tests on held-out results (the dry run used dev data)
```
