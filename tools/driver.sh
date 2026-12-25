#!/usr/bin/env bash
# Started by a HUMAN, as a user who owns the protected files. The agent runs as $FA_AGENT_USER (unprivileged).
# Changes from the runbook, reasons in state/DECISIONS.md: agent/driver are different users; a red streak moves the
# work to a rescue branch instead of destroying it; frozen-file tampering stops the run immediately.
set -uo pipefail; cd "$(dirname "$0")/.."; mkdir -p .runs
MAX_ITERS=${MAX_ITERS:-200}; ITER_BUDGET_USD=${ITER_BUDGET_USD:-4}; TOTAL_CAP_USD=${TOTAL_CAP_USD:?set a total spend cap in USD}
: "${FA_AGENT_USER:?unprivileged user for the agent}"; [ "$(id -u "$FA_AGENT_USER")" -ne 0 ] || { echo "agent must not be root"; exit 1; }
NT="python3 tools/next_task.py"; red=0; noprog=0
for i in $(seq 1 "$MAX_ITERS"); do
  spent=$(jq .spent state/BUDGET.json); awk "BEGIN{exit !($spent >= $TOTAL_CAP_USD)}" && { echo "budget cap"; break; }
  python3 tools/gates/freeze.py verify || exit 1
  before=$($NT --count-done)
  runuser -u "$FA_AGENT_USER" -- timeout 90m claude -p "$(cat PROMPT.md)" --permission-mode dontAsk --max-turns 120 \
    --max-budget-usd "$ITER_BUDGET_USD" --output-format json > ".runs/iter_$i.json" 2> ".runs/iter_$i.err"; rc=$?
  cost=$(jq -r '.total_cost_usd // empty' ".runs/iter_$i.json" 2>/dev/null); cost=${cost:-$ITER_BUDGET_USD}  # unknown cost counts as full
  jq ".spent += $cost" state/BUDGET.json > .runs/b && cat .runs/b > state/BUDGET.json
  python3 tools/gates/freeze.py verify || { echo "STOP: frozen files changed during iteration $i"; exit 1; }
  if bash tools/gates/all.sh > ".runs/gates_$i.log" 2>&1; then red=0; git tag -f green-latest >/dev/null; rm -f state/LAST_GATE_FAILURE.log
  else
    red=$((red+1)); cp ".runs/gates_$i.log" state/LAST_GATE_FAILURE.log
    if [ $red -ge 3 ]; then
      git add -A; git commit -qm "driver: rescue red work"; git branch "rescue/$i-$(date +%s)"; git reset -q --hard green-latest; red=0
      echo "- driver: reverted to green-latest after 3 red iterations (iter $i); work kept on rescue/$i-*" >> state/PROGRESS.md
    fi
  fi
  git add state; git commit -qm "driver: iteration $i" || true
  [ "$($NT --count-done)" -gt "$before" ] && noprog=0 || noprog=$((noprog+1))
  if $NT --all-done && bash tools/gates/final.sh; then echo "PROGRAMME COMPLETE"; touch state/DONE; exit 0; fi
  if $NT --only-blocked || [ $noprog -ge 12 ]; then echo "STALLED: see state/BLOCKERS.md"; touch state/STALLED; exit 2; fi
  [ $rc -eq 0 ] || sleep 60
done
