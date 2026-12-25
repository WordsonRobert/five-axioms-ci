SHELL := /bin/bash
export PATH := /opt/lean/bin:$(PATH)
export MATHLIB_NO_CACHE_ON_UPDATE := 1
.PHONY: quick gates-lite gates final prereg-verify freeze doctor
quick:         ; .venv/bin/python tools/gates/forbidden.py && (cd lean && lake build) && .venv/bin/python -m pytest -q -x tests
gates-lite:    ; LITE=1 bash tools/gates/all.sh
gates:         ; bash tools/gates/all.sh
final:         ; bash tools/gates/final.sh
prereg-verify: ; bash tools/gates/prereg.sh
freeze:        ; .venv/bin/python tools/gates/freeze.py freeze
doctor:        ; lean --version && bwrap --version && .venv/bin/python -m fiveax.determinism --steps 20 >/dev/null && echo "determinism OK (cpu)"
