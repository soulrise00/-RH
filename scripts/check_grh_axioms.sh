#!/usr/bin/env bash
# Runs grh-compact/scripts/PrintAxioms.lean and requires each of the five
# main theorems to depend only on propext, Classical.choice, Quot.sound.
set -uo pipefail
cd "$(dirname "$0")/../grh-lean/grh-compact"
LOG=../../logs/grh-compact
mkdir -p "$LOG"
lake env lean scripts/PrintAxioms.lean > "$LOG/axioms.txt" 2>&1; rc=$?
cat "$LOG/axioms.txt"
ok=$(grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]$" "$LOG/axioms.txt" || true)
{
  echo "## grh-compact"
  echo
  echo "- PrintAxioms exit code: $rc"
  echo "- theorems with only the three standard axioms: $ok / 5"
  echo
  echo '```'; cat "$LOG/axioms.txt"; echo '```'
} | tee "$LOG/summary.md"
[ -n "${GITHUB_STEP_SUMMARY:-}" ] && cat "$LOG/summary.md" >> "$GITHUB_STEP_SUMMARY"
[ "$rc" -eq 0 ] && [ "$ok" -eq 5 ]
