#!/usr/bin/env bash
# FC_PLAN §7 "gold" check on a private VM (Azure/GCP), run by the human author. Clean rebuild of a given commit from a git bundle,
# then `lake comparator` (Lean kernel + nanoda) on every registered-or-registrable statement, then a results tarball to upload.
# usage:  bash gold.sh five-axioms.bundle <commit-sha> [cap_minutes=2880]
# Needs: Ubuntu 22.04/24.04, a NON-root sudo user, >= 32 GB RAM recommended, ~40 GB disk.
set -euo pipefail
BUNDLE=$(realpath "$1"); SHA=$2; CAP=${3:-2880}
[ "$(id -u)" != 0 ] || { echo "run as a normal (non-root) user; Comparator must not run privileged"; exit 1; }
W=$HOME/gold/$SHA; OUT=$HOME/gold/out-$SHA; mkdir -p "$OUT"; exec > >(tee -a "$OUT/gold.log") 2>&1
echo "== gold $SHA  start $(date -u +%FT%TZ)  host $(hostname)  cpus $(nproc)  mem $(free -g | awk '/Mem/{print $2}') GB"
sudo shutdown -h "+$CAP" "gold.sh cost cap" || true          # hard stop even if something hangs

echo "== 1. system packages"
sudo apt-get update -qq && sudo apt-get install -y -qq git curl zstd bubblewrap python3 time build-essential >/dev/null
# Ubuntu 24.04 blocks unprivileged user namespaces by default, and Comparator's bubblewrap sandbox needs them (disposable VM only)
sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0 >/dev/null 2>&1 || true
bwrap --ro-bind / / true || { echo "STOP: bubblewrap cannot create a sandbox on this VM"; exit 1; }

echo "== 2. fresh clone from the bundle (no build artifacts)"
rm -rf "$W"; git clone -q "$BUNDLE" "$W"; cd "$W"; git checkout -q "$SHA"
test "$(git rev-parse HEAD)" = "$SHA"; test ! -e lean/.lake

echo "== 3. toolchain (elan) and hash check against ci/TOOLCHAIN.sha256"
command -v elan >/dev/null || { curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none; }
export PATH=$HOME/.elan/bin:$PATH
cd lean; lean --version; BIN=$(dirname "$(elan which lean)")
( cd "$BIN" && sha256sum -c "$W/ci/TOOLCHAIN.sha256" ) || { echo "STOP: toolchain differs from the pinned v4.37.1 binaries"; exit 1; }
NANODA=$BIN/nanoda_bin; NANODA_OK=no
if [ -x "$NANODA" ]; then ( cd "$BIN" && sha256sum -c "$W/ci/NANODA.sha256" ) && NANODA_OK=yes || NANODA_OK=hash-differs; fi
echo "nanoda: $NANODA_OK"; [ -x "$NANODA" ] || { echo "STOP: nanoda_bin not in the toolchain"; exit 1; }
export PATH=$BIN:$PATH

echo "== 4. Mathlib cache only (documented trust assumption); everything of ours is rebuilt"
lake exe cache get

echo "== 5. protected-file hashes vs the author's manifest copy"
( cd "$W" && sha256sum --quiet -c ci/FROZEN.manifest.copy ) && echo "protected files: OK" || { echo "STOP: protected files differ"; exit 1; }

echo "== 6. pre-build with memory-aware parallelism (kernel modules peak at 4-13 GB each)"
MEMG=$(free -g | awk '/Mem/{print $2}'); P=$(( MEMG / 14 )); [ "$P" -ge 1 ] || P=1; [ "$P" -le "$(nproc)" ] || P=$(nproc)
echo "parallel kernel builds: $P"
lake build FiveAxioms.L2B.Data FiveAxioms.L2BGlue FiveAxioms.A8.Data 2>&1 | tail -2
ls FiveAxioms/L2B/K/*.lean FiveAxioms/A8/*.lean FiveAxioms/A8/S*/*.lean 2>/dev/null | sed 's|\.lean$||; s|/|.|g' \
  | grep -E "\.(K\.|A8\.(S[1-4]\.)?(Cols|Q[0-7]|V[0-7])$)" > "$OUT/kmods.txt"
cat > "$OUT/one.sh" <<'EOS'
m=$1; s=$(date +%s); /usr/bin/time -f "%M %e %U" -o "$2/t_$m" lake build "$m" > "$2/l_$m" 2>&1; e=$?
echo "$m EXIT $e $(cat "$2/t_$m" | tail -1)" >> "$2/kbuild.out"
EOS
xargs -P "$P" -I{} bash "$OUT/one.sh" {} "$OUT" < "$OUT/kmods.txt"
FAILS=$(grep -vc " EXIT 0 " "$OUT/kbuild.out" || true); echo "kernel modules: $(wc -l < "$OUT/kbuild.out") built, $FAILS failed"
[ "$FAILS" = 0 ] || { echo "STOP: some kernel modules failed (see l_* logs)"; tar -C "$HOME/gold" -czf "$HOME/gold-$SHA.tgz" "out-$SHA"; exit 1; }
lake build WIP.ChallengeX SolutionX 2>&1 | tail -2

echo "== 7. Comparator (Lean kernel + nanoda) on every name this commit can register"
python3 - "$W" > /tmp/gold-comparator.json <<'EOP'
import json, subprocess, sys
W = sys.argv[1]; c = json.load(open(f"{W}/lean/comparator.json"))
names = subprocess.run(["python3", f"{W}/tools/xreg_targets.py", "names"], capture_output=True, text=True, check=True).stdout.split()
c["theorem_names"] = [n for n in c["theorem_names"] if not n.startswith("FrozenX.")] + names
print(json.dumps(c))
EOP
python3 -c "import json;print(len(json.load(open('/tmp/gold-comparator.json'))['theorem_names']),'names')"
/usr/bin/time -f "%M %e %U" -o "$OUT/t_comparator" lake comparator --config /tmp/gold-comparator.json 2>&1 | tee "$OUT/comparator.log" | tail -5
CMP=$(grep -q "Your solution is okay" "$OUT/comparator.log" && echo accepted || echo rejected)

echo "== 8. results"
python3 - "$OUT" "$SHA" "$CMP" "$NANODA_OK" "$P" <<'EOP'
import json, sys, platform, pathlib
out, sha, cmp_, nan, p = sys.argv[1:]; o = pathlib.Path(out)
mods = [l.split() for l in (o / "kbuild.out").read_text().splitlines()]
rss, wall, user = (o / "t_comparator").read_text().split()[-3:]
names = json.load(open("/tmp/gold-comparator.json"))["theorem_names"]
json.dump(dict(commit=sha, label="gold-checked (two-kernel)" if cmp_ == "accepted" else "gold FAILED", comparator=cmp_, nanoda_toolchain=nan,
               theorem_names=names, n_kernel_modules=len(mods), kernel_cpu_h=round(sum(float(m[5]) for m in mods) / 3600, 2),
               kernel_max_rss_gb=round(max(int(m[3]) for m in mods) / 2 ** 20, 2), comparator_wall_h=round(float(wall) / 3600, 2),
               comparator_max_rss_gb=round(int(rss) / 2 ** 20, 2), parallel=int(p), host=platform.node()), open(o / "gold.json", "w"), indent=1)
print((o / "gold.json").read_text())
EOP
tar -C "$HOME/gold" -czf "$HOME/gold-$SHA.tgz" "out-$SHA"
echo "== done $(date -u +%FT%TZ). Upload $HOME/gold-$SHA.tgz to the Claude session. Then: sudo shutdown -h now"
