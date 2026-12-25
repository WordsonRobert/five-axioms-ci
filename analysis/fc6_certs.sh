#!/usr/bin/env bash
# FC6 certificate trees: compile the per-seed aggregators and the E_s instances, then audit them.
#
# Why this script exists (state/DECISIONS.md "FC6 imports and lake logs"): lake 4.37 re-prints the module-system warnings of
# Defs.lean (protected, non-module, imports Mathlib) once per weighted import path, so a `lake build` of an aggregator over
# ~200 certificate modules prints 10^8 lines and exceeds the container's memory. The leaves are built by `lake build`
# one module at a time (small logs); the aggregators (ETab, GTab) and the instances (T<s>/EInst) are compiled here with
# `lean -o` directly into lake's output tree (no lake job, so no job log; nothing routes these modules through `lake build`). The kernel checks every declaration exactly as in
# a lake build: same lean binary, same imports, same oleans for every leaf.
#
# usage: bash analysis/fc6_certs.sh [SEED...]   (default 0 1). Writes results/explain/fc6-certs.txt.
set -euo pipefail
cd "$(dirname "$0")/../lean"; export PATH=/opt/lean/bin:$PATH
CERTS=.lake/build/lib/lean   # lean resolves the FiveAxioms package at its first search-path hit, so the oleans go here
OUT=../results/explain/fc6-certs.txt
if [ $# -gt 0 ]; then seeds=("$@"); else seeds=(0 1); fi
comp() {  # comp MODULE: compile <path>.lean to $CERTS/<path>.olean (always recompiled: no stale results)
  local m=$1 p; p=$(echo "$m" | tr . /)
  mkdir -p "$CERTS/$(dirname "$p")"
  rm -f "$CERTS/$p.olean" "$CERTS/$p.ilean"
  local t0; t0=$(date +%s)
  lake env lean -o $CERTS/$p.olean -i $CERTS/$p.ilean $p.lean 2>&1 \
    | grep -v "module system" | grep -E "error|sorry" && { echo "FAIL $m"; exit 1; } || true
  [ -f "$CERTS/$p.olean" ] || { echo "FAIL $m (no olean)"; exit 1; }
  echo "  $m compiled in $(( $(date +%s) - t0 ))s"
}
for s in "${seeds[@]}"; do
  for L in emodules gmodules pmodules rmodules; do
    for m in $(cat FiveAxioms/FC/T$s/$L.txt); do
      [ -f .lake/build/lib/lean/FiveAxioms/FC/T$s/$m.olean ] || { echo "FAIL: leaf FC.T$s.$m not built (lake build FiveAxioms.FC.T$s.$m)"; exit 1; }
    done
  done
  for a in ETab GTab EDef EInst; do comp FiveAxioms.FC.T$s.$a; done
done
A=.lake/CertAudit.lean
{ for s in "${seeds[@]}"; do echo "import FiveAxioms.FC.T$s.EInst"; done
  for s in "${seeds[@]}"; do
    for n in fc5_s$s fc5m_s$s hyp$s R_sound P_sound E_sound gramA gramV gram1 gramQ1 gramQV; do
      case $n in fc5_s*|fc5m_s*) echo "#check @FiveAxioms.FC.T$s.$n";; esac
      echo "#print axioms FiveAxioms.FC.T$s.$n"
    done
  done; } > $A
r=$(lake env lean $A 2>&1 | grep -v "module system")
bad=$(echo "$r" | tr '\n' ' ' | grep -oE "'[^']+' depends on axioms: \[[^]]*\]" | grep -vE "\[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]" || true)
{ echo "# FC6 certificate audit ($(date -u +%F)), seeds ${seeds[*]}"; echo "$r"; } > $OUT
if echo "$r" | grep -qE "error|sorryAx" || [ -n "$bad" ]; then echo "FAIL audit: $bad"; exit 1; fi
echo "OK FC6 certs: seeds ${seeds[*]}; axioms only propext, Classical.choice, Quot.sound -> $OUT"
