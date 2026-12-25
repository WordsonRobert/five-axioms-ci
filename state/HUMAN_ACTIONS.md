# Human-only action queue (FC_PROMPT protocol)

Format: `HA-### | OPEN/DONE | title | commands | unblocks | verify | created at commit`. The agent never does these itself, and per the
author's 2026-12-24 instruction it never pushes.

HA-001 | DONE (author 2026-12-24: "if it's running let it run and if not let it just die"; agent only watches ls-remote read-only) | Cancel (or report) GitHub Actions run `l2b-kernel`; superseded by HA-002. Report the status of GitHub Actions run `l2b-kernel` (started by your push of 8064f3d) | Open
https://github.com/WordsonRobert/five-axioms/actions, click the run, and paste the summary (green/red, and the last lines of any red job).
Note: if it succeeds, the workflow itself pushes a `ci/l2b-results-<run id>` branch to the public repo. Cancel the run if that conflicts
with keeping things private. | unblocks: CX2 (fast path) | verify: `git ls-remote https://github.com/WordsonRobert/five-axioms | grep ci/`
(read-only) | created at commit 8064f3d

HA-002 | DONE (author 2026-12-24: "say fuck it to the git compute and use azure's compute" → no GitHub compute; workflow push trigger disabled) | Decide whether GitHub Actions may be used for FC/CX kernel work (it needs a public repo; conflicts with "keep everything
private") | Reply "Actions OK" or "local only" | unblocks: CX1 run, CX2/CX3 fast path, FC6 shards | verify: author message | created at FC0

HA-003 | DEFERRED (author 2026-12-24: "Azure isn't working currently"; all compute local until the author re-opens it) | Trusted "gold" rebuild VM on Azure (private), per docs/AZURE_RUNBOOK.md; the agent sends a bundle + commit sha when a target is ready for two-kernel checks | Create the VM, set a budget alert and
auto-shutdown, and give the agent a way to submit `scripts/vm/gold.sh` (the agent will write it) | unblocks: "gold-checked" labels for
a0_l2b_30, A8 instances, FC tables | verify: `results/gold/*.json` produced by gold.sh | created at FC0

### HA-004 (2026-12-24): register FrozenX.a0_l2b_30 (X-REG)
- `lean/SolutionX.lean` now imports `FiveAxioms.L2B.Check`. Re-run `bash tools/apply_xreg.sh` to register `FrozenX.a0_l2b_30`.
- **Memory:** lake replays the traces of 345 kernel modules. Use a machine with more than 16 GB, or the VM gold runbook (`docs/AZURE_RUNBOOK.md`).

### HA-005 (2026-12-25): FC-A4 condition 1: protect and hash-pin the E_s files — DONE (applied under explicit author authorisation, 2026-12-25)
- Add `lean/FiveAxioms/FC/EInst.lean`, `lean/FiveAxioms/FC/T0/EInst.lean` and `lean/FiveAxioms/FC/T1/EInst.lean` (or, after
  option A of `docs/xreg/FC_T1_XREG.md`, the `EDef` files) to `tools/gates/protected.txt` and refresh the trust manifest
  (`python tools/gates/freeze.py`).
- unblocks: FC-A4 registration, CX4. verify: `grep -c "FC/.*EInst.lean" tools/gates/protected.txt` ≥ 3.

### HA-006 (2026-12-25): one-line lakefile change `allowNonModules = true` — DONE (applied under explicit author authorisation, 2026-12-25, after the scratch test)
- In `lean/lakefile.toml`, `[[lean_lib]] name = "FiveAxioms"`, add `allowNonModules = true` (DECISIONS "FC6 imports and
  lake logs"). Lets the FC6/FC7 certificate trees join the default target and the G4/G6 gates.
- unblocks: certificate trees under the gates; CX4 (FC-T1-s through lake). verify: `grep -c allowNonModules lean/lakefile.toml` = 1.

### HA-007 (2026-12-25): go-ahead for the FC7 audit run (consumes DECISION look 1) — OPEN (author 2026-12-25: "NOT yet"; prerequisites: public push verified and SHA recorded in AMENDMENTS; I* decision)
- The audit's 64 contexts per seed are drawn with h_1 (FC_PREREG §5), which consumes look 1. Machinery is validated on
  stream 8 (seeds 0 and 1); cost about 38 CPU-min per context, about 80 CPU-h for 128 contexts (local, 4 cores: about 20 h wall).
- Reply "FC7 audit GO" (and, if wanted, I* = 30 or 56; CX3 decides whether 56 is available).
- unblocks: FC7, FC8, FC9. verify: author message.

### HA-008 (2026-12-25): choose the FC-T1-s X-REG layout (CX4) — DONE (author: "option A"; applied under explicit author authorisation, 2026-12-25)
- Read `docs/xreg/FC_T1_XREG.md` and reply "option A" or "option B". unblocks: CX4. verify: author message.

#### Evidence for HA-005, HA-006, HA-008 (2026-12-25)
- HA-008: `FC/T{0,1}/EDef.lean` split out by `analysis/fc6_einst.py`; `analysis/fc6_certs.sh 0 1` OK (standard axioms only).
- HA-006 scratch test (a `git clone --local` copy with the full build tree, lakefile changed there only):
  - valid option: `allowNonModules : Bool` in `/opt/lean/src/lean/lake/Lake/Config/LeanConfig.lean:299` (Lake 5.0.0, Lean 4.37.1);
    it only gates the module-system warning in `fetchImportInfo` (`Lake/Build/Module.lean:489`); compilation is unchanged;
  - LITE gates: "ALL GATES PASSED (LITE=1 PARTIAL_OK=1)";
  - log volume: no-op `lake build` 46.5M lines / 9.4 GB before, 9.46M lines / 1.9 GB after; the gate build log after that
    run 2.03M lines / 0.41 GB. The rest are stored logs of modules built before the change (845 `.trace` files), which
    Lake replays until a module is rebuilt; a rebuilt module's trace has 0 such warnings (FiveAxioms.Independence: 46 → 0).
- HA-005: 49 files pinned (globs in `tools/gates/protected.txt`), the two edited protected files and the 49 made read-only,
  `freeze.py freeze` → 318 files, `freeze.py verify` → OK G1 (318 files). Before the change: OK G1 (269 files); the only
  differences were the 49 new files, `lean/lakefile.toml` and `tools/gates/protected.txt`.

### HA-009 (2026-12-25): publish the local history (prerequisite (1) of HA-007) — DONE (release fc-history-2026-12-25, asset uploaded 16:26:37 UTC, hash verified; explain/AMENDMENTS.md FC-PUBLIC-1)
- **Why not `git push`:** commit 81b905a (the first commit after the public 8064f3d, before the FC0 pre-registration commit
  2f7b392) adds `results/explain/xreg-comparator-generic.log`, 234,877,040 bytes. GitHub (and GitLab Free) reject any push
  whose history contains a file over 100 MiB. Removing it means rewriting history, which changes the FC0 SHA from which the
  DECISION seeds h_k are derived (FC_PREREG §5), so the agent does not propose it.
- **Route (recommended):** attach the exact history as a git bundle to a GitHub Release of the public repo. GitHub records
  the release's publication time server-side; the release notes carry the FC0 SHA, the HEAD SHA and the bundle's SHA-256.
- **Commands** (author's machine, `gh` logged in; the bundle and notes come from the agent: `fc-history-<sha>.bundle`,
  `fc-history-notes.md`):
  ```
  git clone https://github.com/WordsonRobert/five-axioms && cd five-axioms
  git bundle verify ../fc-history-<sha>.bundle          # must print "... is okay"
  sha256sum ../fc-history-<sha>.bundle                  # must equal the value in fc-history-notes.md
  gh release create fc-history-<date> ../fc-history-<sha>.bundle --target 8064f3d \
     --title "Five-Axioms FC history through <sha>" --notes-file ../fc-history-notes.md
  ```
  (The tag `fc-history-<date>` is created by GitHub on 8064f3d; it is not `prereg-v1`.)
- **Verify (agent):** GitHub API for the release (published_at, asset), download the asset, check its SHA-256, clone the
  public repo, fetch the bundle into it, and confirm that 2f7b392 (FC0) and the HEAD SHA are present. Then the HEAD SHA, the
  release URL and published_at go into explain/AMENDMENTS.md before look 1.
- unblocks: HA-007 prerequisite (1). verify: as above.

### HA-010 (2026-12-25): free external compute: a public CI repository for kernel runs (CX3; later FC7) — DONE by author (WordsonRobert/five-axioms-ci, snapshot bf6746a of 8691f9e; l2b56-kernel run #1 dispatched ~16:31 UTC); result: a0_l2b_56 CI-checked (results/explain/ci/l2b56-run1)
- GitHub Actions gives public repositories free standard runners (4 vCPU, 16 GB, 6 h per job, 20 concurrent jobs) with no
  minute limit. The existing `.github/workflows/l2b-kernel.yml` (20 shards) is the template.
- The main history cannot be pushed (HA-009), so the agent prepares a **separate public repo** `five-axioms-ci` whose
  single commit is a snapshot of the sources needed for the kernel run (no history, no large logs), plus the workflow.
  Runner oleans are untrusted (FC_PROMPT rule 9): results are labelled "CI-checked" until a gold run.
- Commands (author): create an empty public repo `WordsonRobert/five-axioms-ci` on github.com, then
  `git clone <snapshot bundle from the agent> five-axioms-ci && cd five-axioms-ci && git remote set-url origin https://github.com/WordsonRobert/five-axioms-ci && git push -u origin main`,
  then Actions → the workflow → "Run workflow".
- verify (agent): read the workflow run and its results branch on the public CI repo (read-only fetch).

### HA-011 (2026-12-25): pin the E_s dependency closure — DONE (applied under explicit author authorisation; AMENDMENTS FC-PIN-2; 27 files; FROZEN 345)
