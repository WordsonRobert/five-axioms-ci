#!/usr/bin/env bash
# FC7 audit on GitHub runners: one stage of .github/workflows/fc7-audit.yml. Every compile is `lean -o` into lake's output tree
# (as analysis/fc6_certs.sh, fc7_certs.sh and fc7_ctx.sh do locally), at most 2 at a time (each peaks at about 6 GB).
#   fc6 SEED                      FC6 tree of the seed: generic imports (lake build), seed modules level by level, then
#                                 analysis/fc6_certs.sh SEED (ETab, GTab, EDef, EInst and their axiom audit)
#   fc7 SEED                      FC7 seed stages: generic K* modules (lake build), analysis/fc7_certs.sh SEED (DLit, atom stage,
#                                 stage V, axiom audit), then the per-context prerequisites (fc7_ctx.sh with no context: D tables,
#                                 KW2, KFwdN)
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
*) echo "usage: fc7_ci.sh fc6|fc7|ctx SEED [MODE SHARD NSHARDS]"; exit 2;;
esac
