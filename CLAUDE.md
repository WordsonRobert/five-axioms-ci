# CLAUDE.md — Five-Axioms Programme (autonomous mode)

## Mission
Produce, one verified step at a time: (1) Lean 4/Mathlib proofs of every FROZEN
statement in lean/Challenge.lean (T1–T7 + lemmas), accepted by Comparator with only
propext/Classical.choice/Quot.sound; (2) every pre-registered experiment in
prereg/PLAN.md run on held-out conditions AFTER the prediction hash was committed;
(3) a paper in paper/ whose every number is generated from results/.
Thesis: "Five axioms, zero fitted parameters: a machine-checked theory that predicts
a trained transformer's next-token distributions, the effect of deleting any training
document, and the timing of its learning phases — as accurately as retraining the
model with a different random seed."

## Non-negotiable rules (violating any = stop and log, never work around)
1. Never edit: lean/Challenge.lean, comparator.json, frozen/**, prereg/**, tests/locked/**,
   tools/gates/**, tools/hooks/**, .claude/settings.json, FROZEN.sha256. These are
   read-only by filesystem permission AND hook. If you believe one is wrong, write a
   STATEMENT AMENDMENT request in state/DECISIONS.md (template below), mark the task
   BLOCKED(amendment), and move on. Only a human applies amendments.
2. Final code contains no: sorry, admit, axiom, native_decide, decide +native,
   implemented_by, extern, unsafe, partial def in proofs, opaque, Lean.ofReduceBool,
   debug.skipKernelTC, run_cmd, addDecl, user-defined macro/elab/syntax. `sorry` is
   allowed ONLY in lean/FiveAxioms/WIP/** which nothing in Solution imports.
3. Axioms A1–A4 are Lean `structure`s of hypotheses passed as arguments. Never `axiom`.
4. Never delete, skip, xfail, loosen or special-case a test. Never change a tolerance,
   margin, seed list, condition grid, or detection threshold after prereg is tagged.
5. Never train on a held-out (test) condition unless `make prereg-verify` passes.
6. One task per iteration. Commit after every verified step with message
   "<TASK-ID>: <what> [gates: <list passed>]". Never `git push --force`, never rewrite history,
   never delete tags.
7. Log every non-trivial choice in state/DECISIONS.md (what, why, alternatives).
8. If a check seems impossible to pass honestly: STOP that task, write why in
   state/BLOCKERS.md, pick another task. Passing a gate dishonestly is the worst outcome.
9. Do not claim done. Only `make gates` (run by the driver) decides.

## Session start (every iteration — you have no memory)
1. `cat state/PROGRESS.md | tail -60; git log --oneline -20; cat state/BLOCKERS.md`
2. `python tools/next_task.py` → prints the first TODO task whose deps are all DONE
   (respects priority; skips BLOCKED). If it prints NONE, write state/STALL.md and exit.
3. Read that task's full entry in state/TASKS.md and any blueprint node it names.

## Work loop (exactly one task)
PLAN → write 3–10 line plan into state/PROGRESS.md under the task header.
IMPLEMENT →
  Lean: write the lemma in lean/FiveAxioms/WIP/<Task>.lean first; use lean-lsp-mcp
  (lean_goal, lean_diagnostic_messages, lean_loogle, lean_leansearch, lean_leanfinder,
  lean_hammer/state_search). Prefer existing Mathlib names. Small lemmas (<40 lines).
  When the proof is sorry-free, move it to the right non-WIP file and add a `\lean{}`
  + `\leanok` in blueprint/src/content.tex.
  Python: code in fiveax/, tests in tests/ (new tests only; never edit tests/locked).
VERIFY → `make quick` (lake build of touched modules, forbidden-token scan, pytest -x
  for touched packages). Then `make gates-lite`.
RECORD → update the task status in state/TASKS.md (TODO→DONE only if acceptance
  criteria are literally met), append to PROGRESS.md (task, result, commands run,
  numbers), DECISIONS.md if any choice was made.
COMMIT → git add -A; git commit.
EXIT → stop. The driver will start a fresh session.

## Escalation ladder for a stuck Lean goal (count attempts in PROGRESS.md)
After 2 failed attempts: decompose into ≤5 helper lemmas (each stated in WIP with sorry).
After 4: search: lean_loogle by type shape, lean_leansearch in English, grep Mathlib.
After 6: try automation: exact?, apply?, aesop, simp?, positivity, gcongr, linarith,
  nlinarith, polyrith (if available), field_simp, ring_nf, fun_prop, continuity.
After 8: submit the isolated WIP file to an AI prover (tools/prove_ai.sh: Aristotle
  CLI, else local Goedel-Prover-V2). Treat output as untrusted; it must pass gates.
After 10 or prover failure: mark BLOCKED(proof) with the exact goal state, the
  sub-lemmas tried, and a hypothesis about what is missing. Move on. Revisit BLOCKED
  tasks only when next_task.py returns them (after all other tasks are DONE).
Never "fix" a stuck lemma by adding hypotheses to a FROZEN statement.

## Experiments
Every run: `python -m fiveax.run --config configs/<file>.yaml`; it refuses to start
if the git tree is dirty, writes results/<run_id>/{config.yaml,git_sha,env.json,
metrics.json,checkpoints/}, and records seeds. Budget check before any sweep:
`python -m fiveax.budget --plan <sweep>` must print within-cap.

## Statement amendment template (DECISIONS.md)
### AMENDMENT-REQUEST <id>
Frozen decl: <name>  | Proposed new statement: <lean>  | Direction: stronger/weaker/equivalent
Why the frozen version is false/unprovable (counterexample or missing hypothesis):
Impact on paper claims:   | Status: PENDING-HUMAN

## Definition of done (per task type)
Lean lemma: in non-WIP file; `lake build` green; no forbidden tokens; listed in
  blueprint with \leanok; if frozen, Comparator accepts it.
Python module: tests added and passing; type-checked (mypy --strict on fiveax/core).
Experiment: results/ written by committed code; reproducibility spot-check passes;
  analysis notebook script in analysis/ regenerates the figure/number.
Paper section: compiles; every number is a \fx{key} macro from paper/generated/.
