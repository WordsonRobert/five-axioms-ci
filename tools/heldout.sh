#!/usr/bin/env bash
# Held-out grid (E8). Refuses unless the strict pre-registration gate passes (tag prereg-v1, clean prereg/, MANIFEST hashes).
# fiveax.run also refuses held-out splits before prereg-v1. Configs: configs/heldout/*.yaml. See docs/GPU_RUNBOOK.md.
set -euo pipefail; cd "$(dirname "$0")/.."
bash tools/gates/prereg.sh
ls configs/heldout/*.yaml | xargs -P "${JOBS:-1}" -I{} .venv/bin/python -m fiveax.run --config {}
