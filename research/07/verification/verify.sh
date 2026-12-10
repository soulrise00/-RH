#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
log=$(mktemp)
trap 'rm -f "$log"' EXIT
lean --version
lake build Prime07
lake env lean Prime07.lean | tee "$log"
python3 - "$log" <<'PY2'
import re, sys
txt=open(sys.argv[1]).read()
found = dict(re.findall(r"'Prime07\.([^']+)' depends on axioms: \[([^]]*)\]",txt))
expected={'signedMassAlgebra','energySplit','scalarMargin','correctionConstantSq'}
assert found.keys()==expected, found
for name, vals in found.items():
    assert {a.strip() for a in vals.split(',') if a.strip()} <= {'propext','Classical.choice','Quot.sound'}, (name, vals)
PY2
lake env lean --run verification/Replay.lean .lake/build/lib/lean/Prime07.olean
python3 -I verification/verify_exact.py
