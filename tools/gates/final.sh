#!/usr/bin/env bash
set -euo pipefail; cd "$(dirname "$0")/../.."; export PATH=/opt/lean/bin:$PATH
PARTIAL_OK=0 bash tools/gates/all.sh
! find lean/FiveAxioms/WIP -name '*.lean' | grep -q . || { echo "FAIL: WIP not empty"; exit 1; }
.venv/bin/python tools/next_task.py --all-done || { echo "FAIL: tasks remain"; exit 1; }
(cd lean && lake check --paranoid)
[ -s paper/main.tex ] && (cd paper && latexmk -pdf -interaction=nonstopmode main.tex) || { echo "FAIL: paper"; exit 1; }
