#!/usr/bin/env bash
# FC7 stage certificates: compile the per-seed stage modules with `lean -o` into lake's output tree (as analysis/fc6_certs.sh
# does for the FC6 trees: no lake job log), then audit their axioms.
#
# Needs the FC6 certificate tree of each seed (bash analysis/fc6_certs.sh SEED) for FiveAxioms.FC.T<s>.EInst.
# usage: [FC7_ONLY_V=1] bash analysis/fc7_certs.sh [SEED...]   (default 0; FC7_ONLY_V=1: stage V only). Writes results/explain/fc7-certs.txt.
set -euo pipefail
cd "$(dirname "$0")/../lean"; export PATH=/opt/lean/bin:$PATH
CERTS=.lake/build/lib/lean
OUT=../results/explain/fc7-certs.txt
if [ $# -gt 0 ]; then seeds=("$@"); else seeds=(0); fi
comp() {
  local m=$1 p; p=$(echo "$m" | tr . /)
  mkdir -p "$CERTS/$(dirname "$p")"
  rm -f "$CERTS/$p.olean" "$CERTS/$p.ilean"
  local t0; t0=$(date +%s)
  lake env lean -o $CERTS/$p.olean -i $CERTS/$p.ilean $p.lean 2>&1 \
    | grep -v "module system" | grep -E "error|sorry" && { echo "FAIL $m"; exit 1; } || true
  [ -f "$CERTS/$p.olean" ] || { echo "FAIL $m (no olean)"; exit 1; }
  echo "  $m compiled in $(( $(date +%s) - t0 ))s"
}
export -f comp; export CERTS
JOBS=${FC7_JOBS:-2}   # parallel compiles of independent chunks (each peaks at about 6 GB)
for s in "${seeds[@]}"; do
  [ -f $CERTS/FiveAxioms/FC/T$s/EInst.olean ] || { echo "FAIL: FC.T$s.EInst not compiled (bash analysis/fc6_certs.sh $s)"; exit 1; }
  if [ "${FC7_ONLY_V:-0}" != 1 ]; then
  [ -f FiveAxioms/FC/T$s/DLit.lean ] || (cd .. && .venv/bin/python analysis/fc7_dlit.py $s) >/dev/null
  comp FiveAxioms.FC.T$s.DLit
  # atom stage: generated chunk files (lean/FiveAxioms/FC/T<s>/A, not committed) from the committed generator
  (cd .. && FC7_SEED=$s .venv/bin/python analysis/fc7_atoms.py) >/dev/null
  comp FiveAxioms.FC.T$s.KW
  { for t in 0 1 2 3 4 5 6 7; do echo FiveAxioms.FC.T$s.A.L$t; done
    for i in $(seq 0 62); do echo FiveAxioms.FC.T$s.A.Q$i; done; } | xargs -P "$JOBS" -I{} bash -c 'comp {}'
  comp FiveAxioms.FC.T$s.A.AggQ
  for k in 0 1 2 3; do echo FiveAxioms.FC.T$s.A.AggS$k; done | xargs -P "$JOBS" -I{} bash -c 'comp {}'
  comp FiveAxioms.FC.T$s.A.Agg
  fi
  # stage V: layer-1 atoms of all tokens and positions as packed literals (A.VAgg.hV), read by every context
  (cd .. && FC7_SEED=$s .venv/bin/python analysis/fc7_atoms.py --only V) >/dev/null
  for k in $(seq 0 62); do echo FiveAxioms.FC.T$s.A.V$k; done | xargs -P "$JOBS" -I{} bash -c 'comp {}'
  comp FiveAxioms.FC.T$s.A.VAgg
done
A=.lake/Cert7Audit.lean
{ for s in "${seeds[@]}"; do echo "import FiveAxioms.FC.T$s.DLit"; echo "import FiveAxioms.FC.T$s.A.Agg"; echo "import FiveAxioms.FC.T$s.A.VAgg"; done
  for s in "${seeds[@]}"; do
    for n in DLit.DL_eq A.t_qtok A.t_qpos A.t_atomsOK A.hV; do echo "#print axioms FiveAxioms.FC.T$s.$n"; done
  done; } > $A
r=$(lake env lean $A 2>&1 | grep -v "module system")
bad=$(echo "$r" | tr '\n' ' ' | grep -oE "'[^']+' depends on axioms: \[[^]]*\]" | grep -vE "\[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]" || true)
{ echo "# FC7 certificate audit ($(date -u +%F)), seeds ${seeds[*]}"; echo "$r"; } > $OUT
if echo "$r" | grep -qE "error|sorryAx" || [ -n "$bad" ]; then echo "FAIL audit: $bad"; exit 1; fi
echo "OK FC7 certs: seeds ${seeds[*]}; axioms only propext, Classical.choice, Quot.sound -> $OUT"
