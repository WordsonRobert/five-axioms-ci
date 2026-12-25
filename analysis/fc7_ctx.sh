#!/usr/bin/env bash
# FC7 per-context certificates (seed 0): build the per-context prerequisites if missing (literal D tables, KW2), then
# compile the generated context modules of each TAG (analysis/fc7_ctx.py) and audit the axioms of E1 … E<imax>.
# Needs the atom stage (bash analysis/fc7_certs.sh $S).
# usage: [FC7_SEED=s] bash analysis/fc7_ctx.sh TAG...      (e.g. s8d0). Writes results/explain/fc7-ctx/<TAG>-lean.txt.
set -euo pipefail
cd "$(dirname "$0")/../lean"; export PATH=/opt/lean/bin:$PATH
CERTS=.lake/build/lib/lean
JOBS=${FC7_JOBS:-2}
comp() {
  local m=$1 p; p=$(echo "$m" | tr . /)
  mkdir -p "$CERTS/$(dirname "$p")"
  rm -f "$CERTS/$p.olean" "$CERTS/$p.ilean"
  local t0; t0=$(date +%s)
  lake env lean -o $CERTS/$p.olean -i $CERTS/$p.ilean $p.lean 2>&1 \
    | grep -v "module system" | grep -E "error|sorry" -A3 && { echo "FAIL $m"; exit 1; } || true
  [ -f "$CERTS/$p.olean" ] || { echo "FAIL $m (no olean)"; exit 1; }
  echo "  $m compiled in $(( $(date +%s) - t0 ))s"
}
export -f comp; export CERTS
S=${FC7_SEED:-0}
T=FiveAxioms.FC.T$S
if [ "$S" = 0 ]; then pre=""; else pre="t$S-"; fi
[ -f $CERTS/FiveAxioms/FC/T$S/A/Agg.olean ] || { echo "FAIL: atom stage missing (bash analysis/fc7_certs.sh $S)"; exit 1; }
if [ ! -f $CERTS/FiveAxioms/FC/T$S/A/DT.olean ] || [ "${FC7_REBUILD_D:-0}" = 1 ]; then
  (cd .. && FC7_SEED=$S .venv/bin/python analysis/fc7_dtab.py) >/dev/null
  # the atom tables decode from the long `tQ` lists: up to 6.2 GB each, so they run one at a time
  for f in hal val hbe vbe hpV vpV hqy vqy hFq vFq hFr vFr; do echo $T.A.D_$f; done | xargs -P "$JOBS" -I{} bash -c 'comp {}'
  for m in $(cd FiveAxioms/FC/T$S/A && ls D_nRa_*.lean D_nPR_*.lean D_sR_*.lean D_nEt_*.lean 2>/dev/null | sed 's/.lean$//') \
      D_nRa D_nPR D_sR D_nEt DT; do comp $T.A.$m; done
fi
[ -f $CERTS/FiveAxioms/FC/KFwdN.olean ] || comp FiveAxioms.FC.KFwdN   # Es_of_none (fallback positions)
if [ ! -f $CERTS/FiveAxioms/FC/T$S/KW2.olean ]; then
  (cd .. && FC7_SEED=$S .venv/bin/python analysis/fc7_atoms.py --only KW2) >/dev/null
  comp $T.KW2
fi
for tag in "$@"; do
  n=$(python3 -c "import json; print(json.load(open('../results/explain/fc7-ctx/$pre$tag.json'))['chunks'])")
  imax=$(python3 -c "import json; print(json.load(open('../results/explain/fc7-ctx/$pre$tag.json'))['imax'])")
  for m in $(cd FiveAxioms/FC/T$S/C && ls X${tag}L*.lean | sed 's/.lean$//'); do echo $T.C.$m; done | xargs -P "$JOBS" -I{} bash -c 'comp {}'
  for part in A F C; do
    comp $T.C.X${tag}${part}d
    for r in 0 1 2 3; do echo $T.C.X${tag}${part}r$r; done | xargs -P "$JOBS" -I{} bash -c 'comp {}'
    comp $T.C.X${tag}${part}
  done
  # chunks interleaved light/heavy (0, n-1, 1, n-2, ...): late positions peak at about 7 GB, early ones at about 4 GB
  for k in $(python3 -c "n=$n; print(*[x for j in range((n+1)//2) for x in dict.fromkeys((j, n-1-j))])"); do
    echo $T.C.X${tag}P$k; done | xargs -P "$JOBS" -I{} bash -c 'comp {}'
  comp $T.C.X$tag
  A=.lake/Ctx7Audit.lean
  { echo "import $T.C.X$tag"
    for i in $(seq 1 $imax); do echo "#check @$T.C.X$tag.E$i"; echo "#print axioms $T.C.X$tag.E$i"; done; } > $A
  r=$(lake env lean $A 2>&1 | grep -v "module system")
  bad=$(echo "$r" | tr '\n' ' ' | grep -oE "'[^']+' depends on axioms: \[[^]]*\]" | grep -vE "\[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]" || true)
  { echo "# FC7 context $tag ($(date -u +%F))"; echo "$r"; } > ../results/explain/fc7-ctx/$pre$tag-lean.txt
  if echo "$r" | grep -qE "error|sorryAx" || [ -n "$bad" ]; then echo "FAIL audit $tag: $bad"; exit 1; fi
  echo "OK FC7 context $tag: E1 … E$imax, axioms only propext, Classical.choice, Quot.sound"
done
