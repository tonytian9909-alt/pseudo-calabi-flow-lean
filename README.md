# Pseudo-Calabi flow in Lean 4

For a smooth Kähler metric on a compact connected complex manifold of positive dimension, the pseudo-Calabi flow exists for all time and is unique in the smooth class. If the Mabuchi energy is proper modulo automorphisms, the **same flow** converges exponentially to a constant scalar curvature Kähler (cscK) metric in the original coordinates.

The [main theorem](PCF/Flow/ManifoldTheorems.lean) proves these conclusions **under explicit hypotheses from the literature**. The [list of hypotheses](PCF/Release.md) separates existence from convergence. One rate $\delta>0$ works for every derivative order $k$, with a constant $C_k$ for each order.

[Paper (PDF)](paper/Formalization-of-Pseudo-Calabi-Flow-in-Lean.pdf) · [LaTeX](paper/main.tex) · [arXiv source](paper/PCF-arXiv-source.tar.gz) · [Flow proof](PCF/README.md) · [LCMA library](LCMA/README.md)

## Verify a checkout

Install [elan](https://github.com/leanprover/elan) and Git. From the repository root in a POSIX shell, run

```sh
sh scripts/verify.sh
```

This checks the release manifest, obtains the dependencies needed on first use, builds with warnings as errors, checks the statements, audits axioms and proof dependencies, and replays selected modules including the whole LCMA library. The first run needs network access. Lean and mathlib are pinned to 4.37.1.

| Command | Purpose |
| --- | --- |
| `sh scripts/verify.sh --fresh` | Replay all three roots and their transitive imports together in an empty Lean kernel. Allow extra time and memory. |
| `sh scripts/check-main.sh --audit-only` | Build and run the statement and proof audits during development, skipping the release hashes and kernel replay. |
| `lake --wfail build LCMA` | Build the independent elliptic library. |
| `lake env lean scripts/MainStatements.lean` | Display the expanded types of the main statements and the literature hypotheses after building. |

The [expanded statement](scripts/CheckPCFStatement.lean) checks the metric equation, uniqueness of the normalized pressure and the quantifiers of the decay estimate. The [proof audit](scripts/MainAudit.lean) follows the existence proof through the LCMA trace estimate and rules out a dependence on properness. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. A kernel check verifies an implication from the stated hypotheses. Comparing each hypothesis with its source is a separate mathematical task.

## How the proofs fit together

Write $F=\log(\omega_\varphi^n/\omega_0^n)$ and let $P$ be the pressure with zero mean for the moving volume. The [trace estimate](LCMA/Trace.lean) supplies a common spatial modulus for $P$ without a prior bound on the ellipticity ratio of each metric.

```mermaid
flowchart TD
    A["Smooth initial metric"] --> B["Local existence and uniqueness"]
    B --> C["Density moments and C⁰ bounds"]
    C --> D["Uniform pressure modulus"]
    L["LCMA trace estimate"] --> D
    D --> E["W¹ᵖ estimate for the log density"]
    E --> F["C²,α control of the potential"]
    F --> G["Uniform restart and global existence"]
    F --> H["Higher regularity at positive times"]
    G --> I["Regular time windows on the same flow"]
    H --> I
    P["Properness modulo automorphisms"] --> I
    I --> J["Dissipation and a cscK cluster point"]
    J --> K["Local stability and exponential convergence"]
```

| Step | Source |
| --- | --- |
| Geometry, pressure and normalization | [Kähler geometry](Kahler) · [Equation](PCF/Equation) |
| Inverse estimates and the local Cauchy problem | [Linearization](PCF/Linearization) · [Short time](PCF/ShortTime) |
| Density bounds and the pressure estimate | [Zeroth order](PCF/C0Estimate) · [LCMA](LCMA) · [Application to pressure](PCF/Continuation/PressureModulus.lean) |
| Gradient bound and finite-time extension | [Gradient estimates](PCF/W1pEstimate) · [Continuation](PCF/Continuation) |
| Higher derivatives and compactness | [Smoothing](PCF/CkAlphaEstimate) · [Properness](PCF/Properness) · [Dissipation](PCF/Dissipation) |
| Convergence in fixed coordinates | [Stability](PCF/Stability) · [Convergence](PCF/Convergence) |
| Assembly on the original manifold | [Flow](PCF/Flow) · [Main theorem](PCF/Main.lean) |

## Independent results and references

- [LCMA](LCMA/README.md) imports the shared geometry and no evolution equations. The [manifold applications](PCF/StaticEstimates.lean) specialize the results to compact Kähler backgrounds.
- [Projection onto the cscK orbit](PCF/Stability/Projection/README.md) constructs the unique nearest potential and a lift by an automorphism. Its three geodesic inputs are separate from the main stability proof.
- [Additional applications](PCF/Applications.lean) cover ordinary Hölder initial data, real density moments and the exact contact identity.
- [Library reuse](PCF/Dependencies.md) documents the formalized Ohsawa–Takegoshi theorem and the [separate positive-slope solver](scripts/solver/README.md). The default build retains `YauEquation` to keep the two TauCeti versions separate.
- The mathematical reviews cover [existence](PCF/ExistenceInputs.md), [convergence and independent flow results](PCF/LimitInputs.md) and [additional elliptic estimates](LCMA/ExternalInputs.md).

## Inspect the statements in Lean

```lean
import PCF.Main
import PCF.Projection
import PCF.Applications
import PCF.StaticEstimates

#check PCF.Flow.manifold_global_and_limit
#check PCF.Flow.manifold_curve_global_and_limit
#check PCF.Flow.manifold_higher_global_and_limit
#check PCF.Flow.manifold_curve_of_volume
#check PCF.Flow.manifold_higher_of_volume
#check PCF.Flow.manifold_classical_flow
#check PCF.Flow.manifold_volume_form
#check PCF.Flow.manifold_window_moments
#check PCF.Flow.manifold_lcma_sources
#check PCF.Flow.manifold_lcma_superpotential
#check PCF.Flow.manifoldProjection
#check PCF.Flow.manifold_projection_retraction
#check PCF.Flow.manifold_projection_window
#print axioms PCF.Flow.manifold_global_and_limit
```
