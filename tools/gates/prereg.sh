#!/usr/bin/env bash
# G2 / prereg-verify. `optional` succeeds while prereg-v1 does not exist yet; after that it is strict.
set -euo pipefail; cd "$(dirname "$0")/../.."
fail(){ echo "FAIL prereg: $*" >&2; exit 1; }
if ! git rev-parse -q --verify refs/tags/prereg-v1 >/dev/null; then
  [ "${1:-}" = optional ] && { echo "OK G2 (not pre-registered yet; held-out runs are refused)"; exit 0; }
  fail "tag prereg-v1 missing"
fi
git merge-base --is-ancestor prereg-v1 HEAD || fail "history rewritten: prereg-v1 is not an ancestor"
[ -s prereg/MANIFEST.sha256 ] || fail "MANIFEST.sha256 missing"
[ -z "$(git status --porcelain -- prereg)" ] && git diff --quiet prereg-v1 -- prereg || fail "prereg/ changed since tag"
(cd prereg && sha256sum --quiet -c MANIFEST.sha256) || fail "hash mismatch"
echo "OK prereg"
