"""Writes .github/workflows/fc7-audit.yml (FC-CI-SPLIT, FC-CI-SPLIT-2). Run from the repository root:
.venv/bin/python analysis/fc7_ci_wf.py. NW must equal MAX_WAVES of analysis/fc7_ci.py."""
NW = 24
SETUP = '''      - uses: actions/checkout@v4
      - name: Pinned files unchanged
        run: sha256sum -c --quiet ci/FROZEN.sha256 && echo "OK $(wc -l < ci/FROZEN.sha256) pinned files"
      - name: Fresh evidence directories (nothing committed may count as this run's evidence)
        run: rm -f results/explain/fc6-certs*.txt results/explain/fc7-certs*.txt; rm -rf results/explain/fc7-ctx
      - name: Disk space
        run: sudo rm -rf /usr/share/dotnet /usr/local/lib/android /opt/ghc /opt/hostedtoolcache/CodeQL; df -h / | tail -1
      - uses: actions/setup-python@v5
        with:
          python-version: "3.13"
      - name: Tools
        run: |
          { command -v /usr/bin/time && command -v zstd; } >/dev/null || { sudo apt-get -qq update && sudo apt-get -qq install -y time zstd; }
          python -m venv .venv && .venv/bin/pip -q install numpy==2.5.5 pyyaml==6.0.5
          for i in 1 2 3 4 5; do curl -sSfL -o elan-init.sh https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh && sh elan-init.sh -y --default-toolchain none && break; echo "elan install attempt $i failed"; sleep $((15 * i)); done
          test -x "$HOME/.elan/bin/lake" || { echo "ELAN NOT INSTALLED (lake missing after 5 attempts)"; exit 1; }
          echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
      - name: Mathlib cache
        working-directory: lean
        run: ok=0; for i in 1 2 3; do lake exe cache get && { ok=1; break; }; echo "cache attempt $i failed"; sleep 30; done; test $ok = 1
'''
INSTALL = '''      - uses: actions/download-artifact@v4
        with:
          name: plan
          path: plan
      - name: Install the generated sources
        run: tar -xf plan/src.tar && echo "$(tar -tf plan/src.tar | wc -l) generated sources"
'''
def prior(seed_expr):
    return f'''      - uses: actions/download-artifact@v4
        with:
          pattern: ob-sg-*
          path: obg
      - uses: actions/download-artifact@v4
        if: matrix.seed != 'g'
        continue-on-error: true
        with:
          pattern: ob-s{seed_expr}-*
          path: obs
      - name: Install the earlier waves (generic modules, then this seed's)
        run: |
          n=0; for f in obg/*/ob.tar.zst obs/*/ob.tar.zst; do [ -f "$f" ] || continue; tar --zstd -xf "$f" -C lean/.lake; n=$((n+1)); done
          rm -rf obg obs; echo "$n earlier shard trees installed"
'''
out = []
out.append('''# FC7 audit and FC confirmation certificates on GitHub runners (FC-CI-SPLIT, explain/AMENDMENTS.md).
# mode diag:  FC6 + FC7 seed trees of seeds 0, 1, then the stream-8 DIAG contexts (DIAGNOSTICS dry run).
# mode look1: the same, then the 64 audit contexts per seed of look 1 (one context per job); with prep_run_id the seed
#             trees of that (passing diag) run are reused instead of rebuilt (same commit required).
# mode conf:  FC6 trees (tables + fc5_s instance) of the confirmation seeds 2, 3, 4 and their axiom audit.
# The generic modules and then the seed trees are built in waves of dependency levels planned by analysis/fc7_ci.py plan
# (FC-CI-SPLIT-2: no lake build anywhere; every module is compiled with lean -o); every job stays far below
# the 350-minute limit. Only evidence produced in this run counts: every job starts from empty evidence directories and
# the summary fails, listing what is missing, if any stage produced none.
name: fc7-audit
on:
  workflow_dispatch:
    inputs:
      mode:
        description: "diag | look1 | conf"
        required: true
        default: diag
        type: choice
        options: [diag, look1, conf]
      prep_run_id:
        description: "look1 only: run id of the passing diag run whose seed trees are reused (blank: build them here)"
        required: false
        default: ""
permissions:
  contents: write
  actions: read
env:
  PY: .venv/bin/python
  PYTHONPATH: .:analysis
  FC7: ${{ inputs.mode == 'conf' && '0' || '1' }}
jobs:
  plan:
    if: inputs.prep_run_id == ''
    runs-on: ubuntu-latest
    timeout-minutes: 60
    outputs:
''')
for w in range(NW):
    out.append(f"      w{w}: ${{{{ steps.plan.outputs.w{w} }}}}\n      n{w}: ${{{{ steps.plan.outputs.n{w} }}}}\n")
out.append("      seeds: ${{ steps.plan.outputs.seeds }}\n    steps:\n")
out.append(SETUP)
out.append('''      - name: Generate the untracked seed sources (refuses if a tracked file changes)
        run: for s in $($PY -c "import sys; sys.path.insert(0, 'analysis'); import fc7_ci; print(*fc7_ci.MODE_SEEDS['${{ inputs.mode }}'])"); do bash analysis/fc7_ci.sh gen $s $FC7; done
      - name: Plan the waves
        id: plan
        run: |
          $PY analysis/fc7_ci.py plan plan ${{ inputs.mode }} | tee -a "$GITHUB_OUTPUT"
          git ls-files --others lean/FiveAxioms/FC | grep '\\.lean$' | tar -cf plan/src.tar -T -
          echo "$(tar -tf plan/src.tar | wc -l) generated sources"
      - uses: actions/upload-artifact@v4
        with:
          name: plan
          path: plan
          if-no-files-found: error
          retention-days: 7
''')
for w in range(NW):
    needs = "[plan]" if w == 0 else f"[plan, w{w-1}]"
    out.append(f'''  w{w}:
    needs: {needs}
    if: ${{{{ !cancelled() && !failure() && needs.plan.result == 'success' && inputs.prep_run_id == '' && needs.plan.outputs.n{w} != '0' && needs.plan.outputs.n{w} != '' }}}}
    runs-on: ubuntu-latest
    timeout-minutes: 240
    strategy:
      fail-fast: false
      matrix: ${{{{ fromJSON(needs.plan.outputs.w{w}) }}}}
    steps:
''')
    out.append(SETUP); out.append(INSTALL)
    if w > 0:
        out.append(prior("${{ matrix.seed }}"))
    out.append(f'''      - name: Compile wave {w}, seed ${{{{ matrix.seed }}}}, shard ${{{{ matrix.shard }}}}
        run: |
          touch stamp; sleep 1
          cat plan/s${{{{ matrix.seed }}}}-w{w}-k${{{{ matrix.shard }}}}.txt | tr ' ' '\\n' | grep -c . | xargs echo modules:
          bash analysis/fc7_ci.sh wave plan/s${{{{ matrix.seed }}}}-w{w}-k${{{{ matrix.shard }}}}.txt
      - name: Pack this shard's new files only
        run: |
          mkdir -p out; (cd lean/.lake && find build -type f -newer ../../stamp) > new.txt; wc -l < new.txt
          tar --zstd -cf out/ob.tar.zst -C lean/.lake -T new.txt
      - uses: actions/upload-artifact@v4
        with:
          name: ob-s${{{{ matrix.seed }}}}-w{w}-k${{{{ matrix.shard }}}}
          path: out/ob.tar.zst
          if-no-files-found: error
          retention-days: 7
      - name: Build log
        if: always()
        run: mkdir -p kb && cp kbuild.out kb/kbuild-s${{{{ matrix.seed }}}}-w{w}-k${{{{ matrix.shard }}}}.txt 2>/dev/null || echo "NO MODULES COMPILED - job ${{{{ job.status }}}} before its compile step (wave {w}, seed ${{{{ matrix.seed }}}}, shard ${{{{ matrix.shard }}}})" > kb/kbuild-s${{{{ matrix.seed }}}}-w{w}-k${{{{ matrix.shard }}}}.txt
      - uses: actions/upload-artifact@v4
        if: always()
        with:
          name: kb-s${{{{ matrix.seed }}}}-w{w}-k${{{{ matrix.shard }}}}
          path: kb
          retention-days: 30
''')
allw = ", ".join(f"w{w}" for w in range(NW))
out.append(f'''  final:
    needs: [plan, {allw}]
    if: ${{{{ !cancelled() && !failure() && needs.plan.result == 'success' && inputs.prep_run_id == '' }}}}
    runs-on: ubuntu-latest
    timeout-minutes: 120
    strategy:
      fail-fast: false
      matrix:
        seed: ${{{{ fromJSON(needs.plan.outputs.seeds) }}}}
    steps:
''')
out.append(SETUP); out.append(INSTALL); out.append(prior("${{ matrix.seed }}"))
out.append('''      - name: Every planned module compiled in this run; axiom audits (stamped with this run id)
        run: bash analysis/fc7_ci.sh audit ${{ matrix.seed }} ${{ github.run_id }} $FC7
      - name: Pack the seed tree for the context jobs
        if: env.FC7 == '1'
        run: |
          mkdir -p out; tar --zstd -cf out/build.tar.zst -C lean/.lake build; cp plan/src.tar out/
          echo "${{ github.sha }}" > out/prep_sha.txt
      - uses: actions/upload-artifact@v4
        if: env.FC7 == '1'
        with:
          name: fc7-s${{ matrix.seed }}
          path: out
          retention-days: 7
      - name: Audit files
        if: always()
        run: |
          mkdir -p aud
          cp results/explain/fc6-certs-s${{ matrix.seed }}.txt aud/ || { echo "MISSING FC6 AUDIT FILE (seed ${{ matrix.seed }})"; exit 1; }
          if [ "${{ inputs.mode }}" != conf ]; then cp results/explain/fc7-certs-s${{ matrix.seed }}.txt aud/ || { echo "MISSING FC7 AUDIT FILE (seed ${{ matrix.seed }}, mode ${{ inputs.mode }})"; exit 1; }; fi
          ls aud
      - uses: actions/upload-artifact@v4
        if: always()
        with:
          name: audit-s${{ matrix.seed }}
          path: aud
          retention-days: 30
  ctx:
    needs: final
    if: always() && inputs.mode != 'conf' && (needs.final.result == 'success' || (needs.final.result == 'skipped' && inputs.prep_run_id != ''))
    runs-on: ubuntu-latest
    timeout-minutes: 300
    strategy:
      fail-fast: false
      matrix:
        seed: [0, 1]
        shard: ${{ fromJSON(inputs.mode == 'look1' && '[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63]' || '[0,1]') }}
    env:
      NSH: ${{ inputs.mode == 'look1' && '64' || '2' }}
    steps:
''')
out.append(SETUP)
out.append('''      - uses: actions/download-artifact@v4
        if: inputs.prep_run_id == ''
        with:
          name: fc7-s${{ matrix.seed }}
          path: in
      - uses: actions/download-artifact@v4
        if: inputs.prep_run_id != ''
        with:
          name: fc7-s${{ matrix.seed }}
          path: in
          run-id: ${{ inputs.prep_run_id }}
          github-token: ${{ github.token }}
      - name: Install the seed tree (a reused tree must come from the same commit)
        run: |
          test "$(cat in/prep_sha.txt)" = "${{ github.sha }}" || { echo "prep tree from commit $(cat in/prep_sha.txt), not ${{ github.sha }}"; exit 1; }
          tar --zstd -xf in/build.tar.zst -C lean/.lake && tar -xf in/src.tar && rm -rf in
      - name: Contexts (generate with I* = 56, kernel-check, audit axioms; one context per job in look1)
        run: |
          mkdir -p results/explain/fc7-ctx
          bash analysis/fc7_ci.sh ctx ${{ matrix.seed }} ${{ inputs.mode }} ${{ matrix.shard }} $NSH
      - name: Pack (only files this job produced, each stamped with this run id)
        if: always()
        run: |
          mkdir -p out/fc7-ctx
          for f in results/explain/fc7-ctx/*.json; do [ -f "$f" ] || continue; b=$(basename "$f" .json); echo "${{ github.run_id }}" > "out/fc7-ctx/$b.run"; done
          cp results/explain/fc7-ctx/* out/fc7-ctx/ 2>/dev/null || true
          cp ctx-times.txt out/ctx-times-s${{ matrix.seed }}-${{ matrix.shard }}.txt 2>/dev/null || true
          cp kbuild.out out/kbuild-ctx-s${{ matrix.seed }}-${{ matrix.shard }}.txt 2>/dev/null || true
      - uses: actions/upload-artifact@v4
        if: always()
        with:
          name: ctx-s${{ matrix.seed }}-${{ matrix.shard }}
          path: out
          retention-days: 30
  assemble:
    needs: [plan, final, ctx]
    if: always()
    runs-on: ubuntu-latest
    timeout-minutes: 60
    steps:
      - uses: actions/checkout@v4
      - name: Pinned files unchanged
        run: sha256sum -c --quiet ci/FROZEN.sha256 && echo "OK $(wc -l < ci/FROZEN.sha256) pinned files"
      - name: Empty evidence directories
        run: rm -rf ev ci_out && mkdir -p ev/ctx ev/audit ev/kb ci_out
      - uses: actions/download-artifact@v4
        if: inputs.mode != 'conf'
        continue-on-error: true
        with:
          pattern: ctx-*
          path: ev/ctx
          merge-multiple: true
      - uses: actions/download-artifact@v4
        if: inputs.prep_run_id == ''
        continue-on-error: true
        with:
          pattern: audit-*
          path: ev/audit
          merge-multiple: true
      - uses: actions/download-artifact@v4
        if: inputs.prep_run_id != ''
        continue-on-error: true
        with:
          pattern: audit-*
          path: ev/audit
          merge-multiple: true
          run-id: ${{ inputs.prep_run_id }}
          github-token: ${{ github.token }}
      - uses: actions/download-artifact@v4
        if: inputs.prep_run_id == ''
        continue-on-error: true
        with:
          pattern: kb-*
          path: ev/kb
          merge-multiple: true
      - name: Summary (this run's evidence only; missing evidence fails loudly)
        run: |
          python3 -m venv .venv && .venv/bin/pip -q install numpy==2.5.5 pyyaml==6.0.5
          A=${{ inputs.prep_run_id }}; A=${A:-${{ github.run_id }}}
          $PY analysis/fc7_ci.py summary ci_out ${{ inputs.mode }} ev ${{ github.run_id }} $A | tee ci_out/summary.txt || echo "SUMMARY FAILED" | tee -a ci_out/summary.txt
      - name: Push results to ci/fc7-${{ inputs.mode }}-results-${{ github.run_id }}-${{ github.run_attempt }}
        if: always()
        run: |
          echo "${{ inputs.prep_run_id }}" > ci_out/prep_run_id
          mkdir -p ci_out/fc7-ctx ci_out/audit
          cp ev/ctx/fc7-ctx/* ci_out/fc7-ctx/ 2>/dev/null || true
          cp ev/ctx/ctx-times-*.txt ci_out/ 2>/dev/null || true
          cp ev/audit/* ci_out/audit/ 2>/dev/null || true
          cat ev/kb/*.txt ev/ctx/kbuild-ctx-*.txt > ci_out/kbuild_all.txt 2>/dev/null || true
          sha256sum analysis/fc7_ci.py analysis/fc7_ci.sh analysis/fc7_ctx.py analysis/fc7_ctx.sh analysis/fc_look.py \\
            lean/FiveAxioms/FC/KFwdN.lean .github/workflows/fc7-audit.yml > ci_out/code.sha256
          cp ci/SOURCE ci_out/ 2>/dev/null || true
          echo "${{ github.sha }}" > ci_out/source_sha; echo "${{ inputs.mode }}" > ci_out/mode; echo "${{ github.run_id }}" > ci_out/run_id
          git config user.name "github-actions"; git config user.email "github-actions@users.noreply.github.com"
          B="ci/fc7-${{ inputs.mode }}-results-${{ github.run_id }}-${{ github.run_attempt }}"
          git checkout --orphan "$B"; git rm -rfq --cached .
          git add -f ci_out; git commit -qm "CI FC7 audit (${{ inputs.mode }}) results for ${{ github.sha }}"
          git push origin "$B"
          grep -q "^ALL_OK True" ci_out/summary.txt || { echo "ALL_OK is not True: see ci_out/summary.txt (MISSING EVIDENCE lines)"; exit 1; }
''')
open(".github/workflows/fc7-audit.yml", "w").write("".join(out))
