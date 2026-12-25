#!/usr/bin/env bash
# G10/G11: tests pass with none skipped/xfailed, and no test present at green-latest has disappeared.
set -euo pipefail; cd "$(dirname "$0")/../.."
ids(){ .venv/bin/python -m pytest --collect-only -q "$@" 2>/dev/null | grep '::' | sort; }
out=$(.venv/bin/python -m pytest -q tests 2>&1) || { echo "$out" | tail -40; echo "FAIL G10"; exit 1; }
echo "$out" | tail -1
if echo "$out" | tail -1 | grep -qE 'skipped|xfailed|deselected'; then echo "FAIL G10: skipped/xfailed tests"; exit 1; fi
if git rev-parse -q --verify refs/tags/green-latest >/dev/null; then
  old=$(git grep -hoE '^def test_\w+' green-latest -- tests | sort); new=$(git grep --untracked -hoE '^def test_\w+' -- tests | sort)
  gone=$(comm -23 <(echo "$old") <(echo "$new")); [ -z "$gone" ] || { echo "FAIL G11 removed: $gone"; exit 1; }
fi
echo "OK G10/G11"
