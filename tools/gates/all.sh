#!/usr/bin/env bash
# Run by the DRIVER. LITE=1 skips G1 (manifest) and Comparator, for use inside an iteration.
export MATHLIB_NO_CACHE_ON_UPDATE=1
set -euo pipefail; cd "$(dirname "$0")/../.."; export PATH=/opt/lean/bin:$PATH; PY=.venv/bin/python
[ "${LITE:-0}" = 1 ] || $PY tools/gates/freeze.py verify
bash tools/gates/prereg.sh optional
if git rev-parse -q --verify refs/tags/plan-frozen >/dev/null; then git merge-base --is-ancestor plan-frozen HEAD || { echo "FAIL G3"; exit 1; }; fi
$PY tools/gates/forbidden.py
(cd lean && lake build 2>&1) > .gate_build.log || { grep -A8 'error' .gate_build.log | head -40; echo "FAIL G4"; exit 1; }
echo "OK G4 build"
$PY tools/gates/axiom_audit.py
$PY tools/gates/blueprint.py
bash tools/gates/tests.sh
$PY -m mypy fiveax | tail -1
$PY tools/gates/results.py
[ "${LITE:-0}" = 1 ] || bash tools/gates/comparator.sh
echo "ALL GATES PASSED (LITE=${LITE:-0} PARTIAL_OK=${PARTIAL_OK:-1})"
