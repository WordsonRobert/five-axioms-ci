"""Run an FC6 table generator with the import-header layout of the committed H and V tables (FC-CONF-PREP).

The committed FC/T{0,1} H_* and V_* modules (with HTab, VTab, VFrames) were generated at e7097cb, before
analysis/flat_imports.py existed, so they carry the generator's own import list. The generators now pass every header
through flat_imports.flatten_text (same environment, different header). This driver disables only that rewrite and runs
the generator unmodified, so H and V modules for any seed get the committed layout. R, P, G and E tables keep the
flattened headers they were committed with: run their generators directly, after htab and vtab and in this order:
fc6_rtab, fc6_ptab, fc6_gram, fc6_etab, fc6_einst (fc6_rtab rewrites Frames.lean with the flattened header, as in the
committed history). Checked: this sequence reproduces the committed FC/T0 and FC/T1 byte for byte.
usage (from analysis/): python fc_noflat.py fc6_htab.py SEED | python fc_noflat.py fc6_vtab.py SEED"""
import runpy
import sys

import flat_imports

flat_imports.flatten_text = lambda text: text
sys.argv = sys.argv[1:]
runpy.run_path(sys.argv[0], run_name="__main__")
