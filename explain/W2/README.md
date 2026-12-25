# W2 reproducibility bundle (Locking In)
- `weights.sha256`: the A0 checkpoints (`explain/checkpoints/a0-s{0..4}/final.pt`). Seed 0 is the A8 kernel target.
- `lean.sha256`: hashes of the Lean sources behind the claims. `axioms.txt`: `#print axioms` output for the headline theorems.
- Rebuild: `cd lean && lake build`. The A8 chunks need about 3 CPU-hours and about 3.6 GB of RAM per process; run at most 3 in parallel on 15 GB.
- Regenerate the certificate data byte-identically: `cd analysis && PYTHONPATH=..:. python x_a8_gen.py 0`, then compare `lean/FiveAxioms/A8/Data.lean`.
- Gates: `PATH=/opt/lean/bin:$PATH LITE=1 bash tools/gates/all.sh` (passed at the commit that added this file).
- Paper: `cd analysis && python paper_numbers.py && cd ../paper && latexmk -pdf explain.tex`.
