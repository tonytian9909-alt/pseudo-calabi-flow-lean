# Checking the positive-slope solver

The ordinary release uses two Lean packages, mathlib and the extension library. The latter ships an abridged TauCeti. This optional check builds only the Kähler geometry needed for the positive-slope equation, using one complete TauCeti revision for both the geometry and the solver.

| Check | What the kernel receives |
| --- | --- |
| `sh scripts/check-ma.sh` | The upstream chart definitions, the extracted `LogVolume` definition, a quantified solver parameter, and the two applications to the flow. |
| The isolated build below | The proof of `MAKH.AB.Auxiliary.solve`, the same coordinate conversion and the conclusion `G.YauEquation` on every finite-index complex model `Fin n → ℂ`. |

Run these commands from the release checkout with elan, Git, curl and Python 3. The build is much larger than the definition check. A fresh temporary directory keeps the two versions of TauCeti separate.

```sh
root=$(pwd)
work=$(mktemp -d)
git init -q "$work/ma"
git -C "$work/ma" fetch --depth=1 --no-tags \
  https://github.com/YijieMiao/AlmostHermitianMA-Lean.git \
  fcbe2e3cb1556454cc6346fcf4466dfc6b2ba100
curl --fail --location --output "$work/tau.tar.gz" \
  https://codeload.github.com/TauCetiProject/TauCeti/tar.gz/8da081f38942c3b2b4930ac863f772106d6ef9d8
python3 scripts/solver/prepare.py "$work/ma" "$work/tau.tar.gz" "$work/positive"
cd "$work/positive"
export LEAN_NUM_THREADS=3
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get $(cat mathlib.txt)
lake build RealWedge
lake env lean -DwarningAsError=true ApplySolver.lean
cd "$root"
```

The [staging script](prepare.py) verifies the TauCeti archive checksum, reads the MAKH Git objects at the pinned revision, and selects the transitive imports of `DiniEndpoint.ABAUXSolve` and `Kahler.ModelMetric`. It copies Lean sources only and records the dependency graph in `sources.json`. The mathlib revision and Lean toolchain come from this checkout. The [port](solver.patch) adapts the upstream proofs to Lean 4.37.1. This includes updated imports, explicit coercions and instantiating a general Schauder estimate with vanishing lower-order coefficients.

[RealWedge](../compat/RealWedge.lean) is compiled with the actual auxiliary solver in place of the definition excerpt. [ApplySolver](ApplySolver.lean) supplies that proof to the same universal solver interface and checks the resulting theorem for unexpected axioms. The background metric and chart frame are constructed each time. This also covers the signed Ricci backgrounds used for the penalties.

The separate build stops at the geometric theorem. The default [PCF entry point](../../PCF/Main.lean) retains the explicit positive-slope premise. Its proof audit and the [applications](../compat/Flow.lean) run against the extension library's own dependency graph. Do not add both vendor trees to one module search path.
