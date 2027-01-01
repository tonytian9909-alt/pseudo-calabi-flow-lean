#!/bin/sh
# Optional, isolated comparison of the real chart and exterior-algebra APIs.
# Set MAKH_GIT to an existing local Git mirror for an offline check.
set -eu
cd "$(dirname "$0")/.."
if ! command -v lake >/dev/null 2>&1 && [ -f "$HOME/.elan/env" ]; then
  . "$HOME/.elan/env"
fi

pin=fcbe2e3cb1556454cc6346fcf4466dfc6b2ba100
repo=${MAKH_GIT:-https://github.com/YijieMiao/AlmostHermitianMA-Lean.git}
lake build Kahler.ModelMetric Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
work=$(mktemp -d "$PWD/.lake/makh-check.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
git init -q "$work"
git -C "$work" fetch -q --no-tags --depth=1 "$repo" "$pin"
test "$(git -C "$work" rev-parse FETCH_HEAD)" = "$pin"

# Exactly the MAKH.Almost closure at the pinned commit, leaves first.
# Read only these Git blobs. The upstream Lake file and vendor tree stay unused.
set -- Projection LeviManifold Matrix WedgeBase Levi Intrinsic Normalization WedgePower \
  LeviTransition LeviCoordinates IntrinsicTrace WedgeHermitian LeviPullback IntrinsicMatrix \
  WedgeInjective IntrinsicWedge IntrinsicMetric IntrinsicDensity IntrinsicNormalization Almost
mkdir -p "$work/src/MAKH" "$work/lib/MAKH"
for mod do
  git -C "$work" show "$pin:MAKH/$mod.lean" > "$work/src/MAKH/$mod.lean"
done

# In mathlib 4.37 parallelepiped takes the scalar field explicitly.
file="$work/src/MAKH/Intrinsic.lean"
test "$(grep -Fc 'volume (parallelepiped b)' "$file")" -eq 1
sed 's/volume (parallelepiped b)/volume (parallelepiped ℝ b)/' "$file" > "$work/patched"
mv "$work/patched" "$file"

# Check the source definition of LogVolume, without importing the solver.
# Retain the original section variables. The two omitted open namespaces only
# occur in the uncompiled PDE proofs that follow this definition.
git -C "$work" show "$pin:DiniEndpoint/ABAUXSolve.lean" > "$work/solver-source"
{
  printf 'module\npublic import MAKH.Almost\n\n'
  awk '
    /^@\[expose\] public section$/ { emit = 1 }
    /^variable \{hw : IsPositiveForm J ωg\}$/ { exit }
    /^open AH CTW Chart Intrinsic TwoPoint$/ { $0 = "open AH Chart Intrinsic" }
    emit { print }
  ' "$work/solver-source"
  printf 'end MAKH.AB.Auxiliary\n'
} > "$work/src/LogVolumeExcerpt.lean"
grep -q '^def LogVolume ' "$work/src/LogVolumeExcerpt.lean"
printf 'Checking MAKH.Almost and the LogVolume definition only (no solver).\n'

# Add the isolated objects after the project paths. No other copy of TauCeti
# enters the module search path, and no MAKH object goes into the main build.
lake env sh -eu -c '
  work=$1
  shift
  export LEAN_PATH="$LEAN_PATH:$work/lib"
  for mod do
    printf "Checking MAKH.%s\n" "$mod"
    lean -DautoImplicit=false -DwarningAsError=true -R "$work/src" \
      -o "$work/lib/MAKH/$mod.olean" "$work/src/MAKH/$mod.lean"
  done
  lean -DautoImplicit=false -DwarningAsError=true -R "$work/src" \
    -o "$work/lib/LogVolumeExcerpt.olean" "$work/src/LogVolumeExcerpt.lean"
  lean -DautoImplicit=false -DwarningAsError=true -R scripts/compat \
    -o "$work/lib/RealWedge.olean" scripts/compat/RealWedge.lean
  lean -DautoImplicit=false -DwarningAsError=true scripts/compat/Flow.lean
' sh "$work" "$@"
