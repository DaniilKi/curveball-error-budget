#!/bin/bash
# Python checks of the hardening pass (run one after the other; each < 6 min, < 2 GB). Lean files are replayed separately
# through the gate (see RESULT.md); never in a loop.
set -e
cd "$(dirname "$0")"
python -X utf8 ../rebuild_curveball.py | tail -1
python -X utf8 independent_rebuild.py | tail -1        # about 5 minutes
python -X utf8 tv_equality.py | tail -1
python -X utf8 tv_equality2.py | tail -1
python -X utf8 strict_example.py | tail -1
python -X utf8 unified_items.py | tail -1
python -X utf8 three_hub_exact.py | tail -1
python -X utf8 three_hub_11k.py 8 | tail -1           # round 2: (1,1,k), k<=8, hand-proved spectrum
python -X utf8 directed_forced.py 5 | tail -1          # round 2: directed forced vertices, n<=5
python -X utf8 bipartite_forced_rows.py | tail -1
python -X utf8 gen_spectral_projections18.py "$(mktemp)" | tail -1
