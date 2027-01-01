#!/bin/sh
# Run this from either the research project or the standalone source archive.
set -eu
cd "$(dirname "$0")/.."
if ! command -v lake >/dev/null 2>&1 && [ -f "$HOME/.elan/env" ]; then
  . "$HOME/.elan/env"
fi

case "$#:${1:-}" in
  0:|1:--fresh) ;;
  *) echo "usage: sh scripts/check-main.sh [--fresh]" >&2; exit 2 ;;
esac
lake --wfail build LCMA PCF PCF.Projection
lake env lean -DwarningAsError=true scripts/CheckLCMA.lean
lake env lean -DwarningAsError=true scripts/CheckContinuation.lean
lake env lean -DwarningAsError=true scripts/CheckPaper.lean
lake env lean -DwarningAsError=true scripts/CheckPCFStatement.lean
lake env lean -DwarningAsError=true scripts/CheckEllipticStatement.lean
lake env lean -DwarningAsError=true scripts/CheckApplications.lean
lake env lean -DwarningAsError=true scripts/CheckProjection.lean
lake env lean -DwarningAsError=true scripts/MainAudit.lean
if ! report=$(lake env lean -DwarningAsError=true scripts/MainStatements.lean); then
  printf '%s\n' "$report" >&2
  exit 1
fi
echo "Public theorem and literature statements checked."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
if [ "$#" -eq 1 ]; then
  lake env leanchecker --fresh -v PCF
  lake env leanchecker --fresh -v PCF.Projection
  lake env leanchecker --fresh -v LCMA
else
  lake env leanchecker -v PCF.Main PCF.Projection PCF.Applications PCF.StaticEstimates \
    PCF.ShortTime.ClassicalInitialEquation PCF.StaticEstimates.ManifoldSuperPotential \
    PCF.StaticEstimates.ManifoldSources LCMA Kahler.SmoothMeasureOrder
fi
