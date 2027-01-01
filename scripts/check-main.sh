#!/bin/sh
# Run from the research project or the standalone distribution.
set -eu
cd "$(dirname "$0")/.."
if ! command -v lake >/dev/null 2>&1 && [ -f "$HOME/.elan/env" ]; then
  . "$HOME/.elan/env"
fi
case "$#:${1:-}" in
  0:|1:--fresh|1:--audit-only) ;;
  *) echo "usage: sh scripts/check-main.sh [--fresh | --audit-only]" >&2; exit 2 ;;
esac

# Avoid printing hundreds of lines of successful #check output. All diagnostics
# must still reach the caller if a statement or an audit fails.
check_lean_file() {
  echo "Checking $1..."
  if ! report=$(lake env lean -DwarningAsError=true "scripts/$1.lean" 2>&1); then
    printf '%s\n' "$report" >&2
    exit 1
  fi
  printf '%s\n' "$report" | sed -n '/audit passed/p; /Checked the dimension split/p'
}

lake --wfail build LCMA PCF PCF.Projection ProofAudit
for check in CheckLCMA CheckContinuation CheckPaper CheckPCFStatement CheckEllipticStatement CheckApplications CheckProjection MainAudit MainStatements; do
  check_lean_file "$check"
done
echo "Statements, proof dependencies and axiom checks passed."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
case "${1:-}" in
  --audit-only) exit 0 ;;
  --fresh)
    echo "Replaying all three roots and their imports in one empty kernel..."
    lake env lean -DwarningAsError=true -R scripts -o .lake/build/lib/lean/ReplayAll.olean scripts/ReplayAll.lean
    lake env leanchecker --fresh -v ReplayAll
    ;;
  *)
    echo "Replaying selected modules and the complete LCMA library..."
    lake env leanchecker -v PCF.Main PCF.Projection PCF.Applications PCF.StaticEstimates \
      PCF.ShortTime.ClassicalInitialEquation PCF.StaticEstimates.ManifoldSuperPotential \
      PCF.StaticEstimates.ManifoldSources LCMA Kahler.SmoothMeasureOrder
    ;;
esac
echo "Kernel replay passed."
