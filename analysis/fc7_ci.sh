#!/usr/bin/env bash
# FC7 audit on GitHub runners: one stage of .github/workflows/fc7-audit.yml. Every compile is `lean -o` into lake's output tree
# (as analysis/fc6_certs.sh, fc7_certs.sh and fc7_ctx.sh do locally), at most 2 at a time (each peaks at about 6 GB).
#   fc6 SEED                      FC6 tree of the seed: generic imports (lake build), seed modules level by level, then
#                                 analysis/fc6_certs.sh SEED (ETab, GTab, EDef, EInst and their axiom audit)
#   fc7 SEED                      FC7 seed stages: generic K* modules (lake build), analysis/fc7_certs.sh SEED (DLit, atom stage,
#                                 stage V, axiom audit), then the per-context prerequisites (fc7_ctx.sh with no context: D tables,
#                                 KW2, KFwdN)
#   wave LIST                     FC-CI-SPLIT: compile the modules of one planned shard (analysis/fc7_ci.py plan), one
#                                 dependency level per line, 2 at a time (the D atom tables one at a time); log in kbuild.out
#   gen SEED FC7                  generate the seed's untracked FC7 sources (atoms, stage V, D tables, KW2, DLit when FC7=1)
#                                 and refuse if any tracked file changed
#   audit SEED RUNID FC7          axiom audits of the seed's compiled trees (the audit blocks of fc6_certs.sh and
#                                 fc7_certs.sh, without recompiling), stamped with RUNID: results/explain/fc{6,7}-certs-s<S>.txt
#   ctx SEED MODE SHARD NSHARDS   the shard's contexts (analysis/fc7_ci.py contexts): generate (fc7_ctx.py, I* = 56) and
#                                 kernel-check (fc7_ctx.sh), one context at a time
set -euo pipefail
cd "$(dirname "$0")/.."
ROOT=$PWD
PY=${PY:-python3}
export PYTHONPATH=$ROOT:$ROOT/analysis
stage=$1; S=$2
CERTS=lean/.lake/build/lib/lean
case $stage in
fc6)
  (cd lean && $PY ../analysis/fc7_ci.py fc6-generic "$S" | xargs lake build 2>&1 | tail -3)
  $PY analysis/fc7_ci.py fc6-levels "$S" > fc6-levels.txt
  cat > comp1.sh <<'EOF'
m=$1; p=$(echo "$m" | tr . /); cd lean
mkdir -p ".lake/build/lib/lean/$(dirname "$p")"; t0=$(date +%s)
/usr/bin/time -f "%M" -o "../time_$m.txt" lake env lean -o ".lake/build/lib/lean/$p.olean" -i ".lake/build/lib/lean/$p.ilean" "$p.lean" > "../log_$m.txt" 2>&1; e=$?
grep -v "module system" "../log_$m.txt" | grep -qE "error|sorry" && e=1
[ -f ".lake/build/lib/lean/$p.olean" ] || e=1
echo "$m EXIT $e $(( $(date +%s) - t0 ))s peak $(tail -1 "../time_$m.txt" | tr -dc 0-9)KB" >> ../kbuild.out
exit $e
EOF
  lv=0
  while read -r line; do
    echo "level $lv: $(echo "$line" | wc -w) modules"
    echo "$line" | tr ' ' '\n' | xargs -P 2 -I{} bash comp1.sh {} || { echo "FAIL at level $lv"; grep -v " EXIT 0 " kbuild.out; exit 1; }
    lv=$((lv + 1))
  done < fc6-levels.txt
  bash analysis/fc6_certs.sh "$S"
  ;;
fc7)
  (cd lean && $PY ../analysis/fc7_ci.py fc7-generic | xargs lake build 2>&1 | tail -3)
  FC7_JOBS=2 bash analysis/fc7_certs.sh "$S"
  mv results/explain/fc7-certs.txt "results/explain/fc7-certs-s$S.txt"
  FC7_SEED=$S FC7_JOBS=2 bash analysis/fc7_ctx.sh
  ;;
wave)
  LIST=$2
  cat > comp1.sh <<'EOF'
m=$1; p=$(echo "$m" | tr . /); cd lean
mkdir -p ".lake/build/lib/lean/$(dirname "$p")"; rm -f ".lake/build/lib/lean/$p.olean" ".lake/build/lib/lean/$p.ilean"; t0=$(date +%s)
/usr/bin/time -f "%M" -o "../time_$m.txt" lake env lean -o ".lake/build/lib/lean/$p.olean" -i ".lake/build/lib/lean/$p.ilean" "$p.lean" > "../log_$m.txt" 2>&1; e=$?
grep -v "module system" "../log_$m.txt" | grep -qE "error|sorry" && e=1
[ -f ".lake/build/lib/lean/$p.olean" ] || e=1
echo "$m EXIT $e $(( $(date +%s) - t0 ))s peak $(tail -1 "../time_$m.txt" | tr -dc 0-9)KB" >> ../kbuild.out
[ $e = 0 ] || { echo "FAIL $m"; grep -v "module system" "../log_$m.txt" | grep -E "error|sorry" -A3 | head -20; }
exit $e
EOF
  lv=0
  while read -r line; do
    [ -n "$line" ] || continue
    echo "level $lv: $(echo "$line" | wc -w) modules ($(date -u +%T))"
    par=$(echo "$line" | tr ' ' '\n' | grep -vE '\.A\.D_(nRa|nPR|sR|nEt)' || true)
    ser=$(echo "$line" | tr ' ' '\n' | grep -E '\.A\.D_(nRa|nPR|sR|nEt)' || true)
    [ -z "$par" ] || echo "$par" | xargs -P 2 -I{} bash comp1.sh {} || { echo "FAIL at level $lv"; grep -v " EXIT 0 " kbuild.out; exit 1; }
    [ -z "$ser" ] || echo "$ser" | xargs -P 1 -I{} bash comp1.sh {} || { echo "FAIL at level $lv"; grep -v " EXIT 0 " kbuild.out; exit 1; }
    lv=$((lv + 1))
  done < "$LIST"
  ;;
gen)
  FC7=$3
  if [ "$FC7" = 1 ]; then
    [ -f lean/FiveAxioms/FC/T$S/DLit.lean ] || $PY analysis/fc7_dlit.py "$S" > /dev/null
    FC7_SEED=$S $PY analysis/fc7_atoms.py > /dev/null
    FC7_SEED=$S $PY analysis/fc7_atoms.py --only V > /dev/null
    FC7_SEED=$S $PY analysis/fc7_dtab.py > /dev/null
    [ -f lean/FiveAxioms/FC/T$S/KW2.lean ] || FC7_SEED=$S $PY analysis/fc7_atoms.py --only KW2 > /dev/null
  fi
  git diff --exit-code --stat -- lean analysis fiveax || { echo "FAIL: a generator changed a tracked file"; exit 1; }
  ;;
audit)
  RUNID=$3; FC7=$4
  MODS=$($PY analysis/fc7_ci.py modules "$S" "$FC7")
  for m in $MODS; do
    [ -f "$CERTS/$(echo "$m" | tr . /).olean" ] || { echo "FAIL: $m was not compiled in this run"; exit 1; }
  done
  echo "all $(echo "$MODS" | wc -w) planned modules of seed $S compiled"
  cd lean
  aud() {  # aud OUTFILE TITLE LEANFILE
    local r bad; r=$(lake env lean "$3" 2>&1 | grep -v "module system")
    bad=$(echo "$r" | tr '\n' ' ' | grep -oE "'[^']+' depends on axioms: \[[^]]*\]" | grep -vE "\[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]" || true)
    { echo "# $2 ($(date -u +%F)), seed $S, run $RUNID"; echo "$r"; } > "$1"
    if echo "$r" | grep -qE "error|sorryAx" || [ -n "$bad" ]; then echo "FAIL audit $2: $bad"; return 1; fi
    echo "OK $2 seed $S: axioms only propext, Classical.choice, Quot.sound"
  }
  A=.lake/CertAudit.lean
  { echo "import FiveAxioms.FC.T$S.EInst"
    for n in fc5_s$S fc5m_s$S hyp$S R_sound P_sound E_sound gramA gramV gram1 gramQ1 gramQV; do
      case $n in fc5_s*|fc5m_s*) echo "#check @FiveAxioms.FC.T$S.$n";; esac
      echo "#print axioms FiveAxioms.FC.T$S.$n"
    done; } > $A
  aud ../results/explain/fc6-certs-s$S.txt "FC6 certificate audit" $A
  if [ "$FC7" = 1 ]; then
    A=.lake/Cert7Audit.lean
    { echo "import FiveAxioms.FC.T$S.DLit"; echo "import FiveAxioms.FC.T$S.A.Agg"; echo "import FiveAxioms.FC.T$S.A.VAgg"
      for n in DLit.DL_eq A.t_qtok A.t_qpos A.t_atomsOK A.hV; do echo "#print axioms FiveAxioms.FC.T$S.$n"; done; } > $A
    aud ../results/explain/fc7-certs-s$S.txt "FC7 certificate audit" $A
  fi
  ;;
ctx)
  MODE=$3; SH=$4; NSH=$5
  $PY analysis/fc7_ci.py contexts "$MODE" "$S" "$SH" "$NSH" > ctx-args.txt
  while read -r arg; do
    [ -n "$arg" ] || continue
    tag=$($PY -c "import sys; sys.path.insert(0, 'analysis'); import fc7_ci; print(fc7_ci.tag_of('$arg'))")
    t0=$(date +%s)
    # shellcheck disable=SC2086
    FC7_SEED=$S $PY analysis/fc7_ctx.py $arg --imax 56 --chunk 3
    FC7_SEED=$S FC7_JOBS=2 bash analysis/fc7_ctx.sh "$tag"
    echo "context $tag seed $S done in $(( $(date +%s) - t0 ))s" | tee -a ctx-times.txt
  done < ctx-args.txt
  ;;
*) echo "usage: fc7_ci.sh wave LIST | gen SEED FC7 | audit SEED RUNID FC7 | ctx SEED MODE SHARD NSHARDS"; exit 2;;
esac
