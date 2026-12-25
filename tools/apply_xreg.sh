#!/usr/bin/env bash
# X-REG: register the FrozenX statements with Comparator (docs/XREG_REVIEW.md). FOR THE HUMAN AUTHOR ONLY; the agent must not run it.
# Shows the diffs to lean/comparator.json, lean/lakefile.toml and tools/gates/protected.txt, asks for confirmation, applies them,
# builds the two Comparator modules (rolls back on failure), re-protects the files and refreshes the trust manifest.
# usage: bash tools/apply_xreg.sh [--generic-only]     (re-run later to add FrozenX.a0_l2b_30 once lean/SolutionX.lean imports it)
set -euo pipefail
cd "$(dirname "$0")/.."
ROOT=$PWD; PY=python3; [ -x .venv/bin/python ] && PY=.venv/bin/python
FLAG=${1:-}; [ -z "$FLAG" ] || [ "$FLAG" = --generic-only ] || { echo "unknown option $FLAG"; exit 2; }
export PATH=/opt/lean/bin:$HOME/.elan/bin:$PATH
FILES=(lean/comparator.json lean/lakefile.toml tools/gates/protected.txt)
KINDS=(comparator lakefile protected)
TMP=$(mktemp -d); trap 'rm -rf "$TMP"' EXIT

[ "$(id -u)" = 0 ] && echo "note: running as root. Comparator itself must later run as an unprivileged user."

echo "== 1. Preconditions"
if [ -n "$(git status --porcelain -- "${FILES[@]}" lean/WIP lean/SolutionX.lean)" ]; then
  echo "STOP: uncommitted changes in the files this touches:"; git status --short -- "${FILES[@]}" lean/WIP lean/SolutionX.lean; exit 1
fi
echo "-- reviewed closure unchanged (docs/XREG_CLOSURE.sha256)"
sha256sum --quiet -c docs/XREG_CLOSURE.sha256 || { echo "STOP: a challenge-closure file changed since the review. Regenerate and re-review."; exit 1; }
cmp -s <($PY tools/xreg_targets.py closure) <(awk '{print $2}' docs/XREG_CLOSURE.sha256) \
  || { echo "STOP: the challenge closure has different files from the reviewed list."; exit 1; }
MAN=${FIVEAX_TRUST:-/etc/fiveax}/FROZEN.sha256
if [ -f "$MAN" ]; then
  echo "-- trust manifest $MAN: verify before editing"
  $PY tools/gates/freeze.py verify || { echo "STOP: protected files already differ from the manifest; resolve that first."; exit 1; }
else
  echo "note: $MAN does not exist yet; it will be created by the freeze step."
fi

echo; echo "== 2. Proposed changes"
for k in 0 1 2; do
  $PY tools/xreg_targets.py "${KINDS[$k]}" $FLAG > "$TMP/$k"
  echo "---- ${FILES[$k]}"
  diff -u --label "a/${FILES[$k]}" --label "b/${FILES[$k]}" "${FILES[$k]}" "$TMP/$k" || true
done
$PY -c "import json,sys; json.load(open(sys.argv[1]))" "$TMP/0"
echo; echo "Registered FrozenX names ($($PY tools/xreg_targets.py names $FLAG | wc -l)):"
$PY tools/xreg_targets.py names $FLAG | sed 's/^/  /'
grep -qE '^import FiveAxioms\.L2B\.Check$' lean/SolutionX.lean || echo "  (FrozenX.a0_l2b_30 not included: lean/SolutionX.lean does not import FiveAxioms.L2B.Check yet)"
if cmp -s "$TMP/0" lean/comparator.json && cmp -s "$TMP/1" lean/lakefile.toml && cmp -s "$TMP/2" tools/gates/protected.txt; then
  echo; echo "Nothing to change: already applied."; exit 0
fi

echo; read -r -p "Type APPLY to make these changes: " ans
[ "$ans" = APPLY ] || { echo "Aborted; nothing changed."; exit 1; }

echo; echo "== 3. Apply"
for k in 0 1 2; do cp -p "${FILES[$k]}" "$TMP/bak$k"; done
rollback() {
  echo "ROLLING BACK"
  for k in 0 1 2; do chmod u+w "${FILES[$k]}"; cp "$TMP/bak$k" "${FILES[$k]}"; chmod a-w "${FILES[$k]}"; done
  exit 1
}
for k in 0 1 2; do chmod u+w "${FILES[$k]}"; cat "$TMP/$k" > "${FILES[$k]}"; done

echo "-- build the Comparator modules (the frozen modules are reused, not rebuilt)"
if ! ( cd lean && lake build WIP.ChallengeX SolutionX ) > "$TMP/build.log" 2>&1; then
  grep -E "error" "$TMP/build.log" | head -20; echo "build failed (full log kept at $ROOT/xreg_build.log)"; cp "$TMP/build.log" xreg_build.log; rollback
fi
tail -1 "$TMP/build.log"
git diff --quiet -- lean/lake-manifest.json || { echo "lake-manifest.json changed unexpectedly"; git checkout -- lean/lake-manifest.json; rollback; }

echo "-- axiom spot check"
printf 'import SolutionX\n' > "$TMP/ax.lean"
$PY tools/xreg_targets.py names $FLAG | sed 's/^/#print axioms /' >> "$TMP/ax.lean"
( cd lean && lake env lean "$TMP/ax.lean" ) > "$TMP/ax.out" 2>&1 || { cat "$TMP/ax.out"; rollback; }
n=$($PY tools/xreg_targets.py names $FLAG | wc -l)
ok=$(grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$TMP/ax.out" || true)
[ "$ok" = "$n" ] || { echo "axiom check: $ok of $n clean"; cat "$TMP/ax.out"; rollback; }
echo "   $ok of $n names use only propext, Classical.choice, Quot.sound"

echo; echo "== 4. Re-protect"
chmod a-w "${FILES[@]}"
mapfile -t CL < <(awk '{print $2}' docs/XREG_CLOSURE.sha256)
chmod a-w "${CL[@]}"
echo "   read-only: ${#FILES[@]} edited files + ${#CL[@]} challenge-closure files (the hook reads the new protected.txt)"

echo; echo "== 5. Hashes"
if [ -w "$(dirname "$MAN")" ] || [ ! -e "$(dirname "$MAN")" -a -w "$(dirname "$(dirname "$MAN")")" ]; then
  $PY tools/gates/freeze.py freeze
else
  echo "-- $MAN needs elevated rights"; sudo env FIVEAX_TRUST="${FIVEAX_TRUST:-/etc/fiveax}" "$PY" tools/gates/freeze.py freeze
fi
$PY tools/gates/freeze.py verify

echo; echo "== Done. Next:"
echo "  1. Full Comparator gate (long; see docs/XREG_REVIEW.md, cost note), as a non-root user:"
echo "       PARTIAL_OK=0 bash tools/gates/comparator.sh"
echo "  2. Commit:  git add ${FILES[*]} && git commit -m 'X-REG: register FrozenX statements with Comparator (human)'"
echo "  3. Paste into state/DECISIONS.md under AMENDMENT-REQUEST X-REG:"
echo "       Status: APPLIED $(date -u +%F) by the author ($n FrozenX names${FLAG:+, $FLAG}); G7 result: <fill in>"
