#!/usr/bin/env bash
# Run in formal/ after lake build Erdos265. Requires Lean 4.36.0 on PATH.
set -euo pipefail
export LEAN_NUM_THREADS=1
LEAN_PATH="$(lake env printenv LEAN_PATH)"
test -n "$LEAN_PATH"
export LEAN_PATH
mkdir -p logs
lean -j1 -s65536 -DwarningAsError=true ci/Axioms.lean 2>&1 | tee logs/axioms.txt
rc=0
lean -j1 -s65536 -DwarningAsError=true ci/Negative.lean >logs/negative.txt 2>&1 || rc=$?
cat logs/negative.txt
python3 -B ci/check.py logs/axioms.txt logs/negative.txt "$rc"
leanchecker -v --fresh Erdos265 2>&1 | tee logs/kernel.txt
grep -Fxq 'replaying Erdos265 with --fresh' logs/kernel.txt
echo 'Kernel replay completed.'
