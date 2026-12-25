#!/usr/bin/env bash
# G7. Built-in `lake comparator` (leanprover/comparator is deprecated since v4.35).
# Partial mode judges only the names whose task is DONE, and a rejection of those ALWAYS fails.
# (The runbook's `comparator || [ $PARTIAL_OK = 1 ]` would have ignored every rejection.)
set -euo pipefail; cd "$(dirname "$0")/../../lean"; export PATH=/opt/lean/bin:$PATH MATHLIB_NO_CACHE_ON_UPDATE=1
cfg=comparator.json
if [ "${PARTIAL_OK:-1}" = 1 ]; then
  cfg=$(mktemp --suffix .json); trap 'rm -f "$cfg"' EXIT
  ../.venv/bin/python ../tools/gates/partial.py > "$cfg"
fi
lake comparator --config "$cfg"
