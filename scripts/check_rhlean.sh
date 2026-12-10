#!/usr/bin/env bash
# Checks every top-level .lean file of rhlean/ with `lake env lean`.
# Each file imports Mathlib only, so the files are independent.
# Fails if a file has an error, if any declaration uses `sorry`,
# if a `#print axioms` line lists an axiom other than
# propext, Classical.choice, Quot.sound, if a file declares its own
# `axiom`, or if a file has no `#print axioms` line at all.
set -uo pipefail
cd "$(dirname "$0")/../rhlean"
LOG=../logs/rhlean
mkdir -p "$LOG"
JOBS="${JOBS:-2}"
ls Q*.lean RhleanQ1.lean | sort > "$LOG/files.txt"
# Source checks: no file may declare an axiom, and every file must print
# the axioms of its theorems so that the check below covers it.
own_axiom=$(grep -lE '^[[:space:]]*(private[[:space:]]+|protected[[:space:]]+)?axiom[[:space:]]' $(cat "$LOG/files.txt") || true)
no_print=$(for f in $(cat "$LOG/files.txt"); do grep -q '^#print axioms ' "$f" || echo "$f"; done)
: > "$LOG/status.txt"
xargs -P "$JOBS" -I{} bash -c '
  f="{}"; start=$(date +%s)
  timeout 3000 lake env lean "$f" > "'"$LOG"'/$f.log" 2>&1; rc=$?
  echo "$f rc=$rc time=$(( $(date +%s) - start ))s" >> "'"$LOG"'/status.txt"
' < "$LOG/files.txt"
sort -o "$LOG/status.txt" "$LOG/status.txt"

failed=$(grep -v " rc=0 " "$LOG/status.txt" | awk '{print $1}')
sorry=$(grep -l "declaration uses 'sorry'" "$LOG"/*.lean.log 2>/dev/null | xargs -r -n1 basename | sed 's/\.log$//')
grep -h "depends on axioms" "$LOG"/*.lean.log | sort -u > "$LOG/axioms.txt" || true
grep -h "does not depend on any axioms" "$LOG"/*.lean.log | sort -u >> "$LOG/axioms.txt" || true
bad_axioms=$(grep "depends on axioms" "$LOG/axioms.txt" | while IFS= read -r line; do
  list=$(echo "$line" | sed 's/.*depends on axioms: \[\(.*\)\]$/\1/' | tr ',' '\n' | tr -d ' ')
  for a in $list; do case "$a" in propext|Classical.choice|Quot.sound) ;; *) echo "$line"; break;; esac; done
done)

{
  echo "## rhlean"
  echo
  echo "- files checked: $(wc -l < "$LOG/files.txt")"
  echo "- files with errors: $(echo -n "$failed" | grep -c . || true)"
  echo "- files using sorry: $(echo -n "$sorry" | grep -c . || true)"
  echo "- axiom lines outside {propext, Classical.choice, Quot.sound}: $(echo -n "$bad_axioms" | grep -c . || true)"
  echo "- \`#print axioms\` lines checked: $(grep -c . "$LOG/axioms.txt" || true) distinct"
  echo "- files declaring their own axiom: $(echo -n "$own_axiom" | grep -c . || true)"
  echo "- files without a \`#print axioms\` line: $(echo -n "$no_print" | grep -c . || true)"
  echo
  echo "### Main theorems"
  echo '```'
  grep -E "'(Glog_implies_RH|G_implies_RH|landau_mellin|landau_mellin_strip)'" "$LOG/axioms.txt" || echo "(main theorem axiom lines not found)"
  echo '```'
  [ -n "$failed" ] && { echo "### Files with errors"; echo "$failed" | sed 's/^/- /'; }
  [ -n "$sorry" ] && { echo "### Files using sorry"; echo "$sorry" | sed 's/^/- /'; }
  [ -n "$bad_axioms" ] && { echo "### Nonstandard axioms"; echo '```'; echo "$bad_axioms"; echo '```'; }
  [ -n "$own_axiom" ] && { echo "### Files declaring an axiom"; echo "$own_axiom" | sed 's/^/- /'; }
  [ -n "$no_print" ] && { echo "### Files without #print axioms"; echo "$no_print" | sed 's/^/- /'; }
} > "$LOG/summary.md"
cat "$LOG/summary.md"
[ -n "${GITHUB_STEP_SUMMARY:-}" ] && cat "$LOG/summary.md" >> "$GITHUB_STEP_SUMMARY"

grep -q "'Glog_implies_RH' depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$LOG/axioms.txt" || { echo "Glog_implies_RH axiom check missing or failed"; exit 1; }
[ -z "$failed" ] && [ -z "$sorry" ] && [ -z "$bad_axioms" ] && [ -z "$own_axiom" ] && [ -z "$no_print" ]
