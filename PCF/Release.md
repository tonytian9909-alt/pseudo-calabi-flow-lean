# Main theorem and scope

The [proof guide](README.md) traces the argument from local existence to convergence. The [main theorem](Flow/ManifoldTheorems.lean) combines both conclusions in one Lean statement.

```lean
import PCF.Main

#check PCF.Flow.manifold_global_and_limit
#check PCF.Flow.manifold_curve_global_and_limit
#check PCF.Flow.manifold_higher_global_and_limit
#check PCF.Flow.manifold_curve_of_volume
#check PCF.Flow.manifold_higher_of_volume
#check PCF.Flow.TangentFlow.curvatureAt
#print PCF.Flow.TangentLimit
```

## Statement

Let $X$ be a compact connected complex manifold of complex dimension $n>0$. The smooth initial Kähler metric $g_0$ and the background $g$ lie in the same Kähler class. In Lean, their fundamental forms differ by the exterior derivative of a smooth real one-form.

1. **Global existence and uniqueness.** Under the existence inputs below there is a smooth metric flow $m(t)$ with $m(0)=g_0$ for all $t\ge0$. Its potential $U(t)$ has zero Aubin–Mabuchi energy. Uniqueness compares [cohomologous metric families](Equation/MetricPath.lean) satisfying the [trace equation](Equation/MetricEquation.lean) on a common forward interval containing zero. The families are jointly smooth up to the initial time. A competing solution need not come with a choice of potential.
2. **Pressure and velocity.** At each time the pressure has zero mean in the moving volume and is unique. The [pressure normalization](Equation/PressureGauge.lean) and [curvature equation](Main.lean) concern the same $U$. The velocity $v=\partial_t U$ satisfies $\Delta_{m(t)}v=\bar S-S_{m(t)}$ and has zero moving mean. At $t=0$ the derivative is from the right. The [mixed energy identity](Equation/MixedEnergy.lean) gives a common normalization for the evolving and limiting potentials.
3. **Exponential convergence.** Impose the three comparisons below and [properness modulo automorphisms](https://arxiv.org/pdf/2612.44063v1#page=71) after fixing this global solution. There is a smooth cscK metric $g_\infty$ in the same class with normalized potential $\psi$. A single $\delta>0$ works for every integer $k\ge0$. For each $k$ some $C_k\ge0$ satisfies, for all $t\ge0$,

$$
\|U(t)-\psi\|_{C^{k+2}(g)}
+\|\omega_{m(t)}-\omega_{g_\infty}\|_{C^k(g)}
\le C_k e^{-\delta t}.
$$

The [covariant norms](../Kahler/Covariant/CovariantNorm.lean) use the original background. The conclusion holds in the original coordinates. The [properness predicate](../Kahler/FormProper.lean) requires a lower bound for the Mabuchi energy on the zero-energy slice and divergence of that energy along every sequence escaping in $d_1$ orbit distance. See the [local formulation](../Kahler/LocalProper.lean) and [coordinate conversion](Properness/FormProperness.lean).

The [three comparisons](Flow/OriginalReferences.lean) use the input background. The Darvas comparison uses its [unit-volume multiple](../Kahler/PathDistance/LocalUnitD1.lean), while both Berman–Berndtsson comparisons retain the original form. The [normalized potentials](Flow/OriginalEnergy.lean) are unique.

## Literature hypotheses

The [curve](Flow/CurveTheorems.lean) and [higher-dimensional](Main.lean) statements expand the input structure. Lean checks the [dimension split](Flow/ReferencesByDimension.lean). The linked reviews compare each predicate with the cited result, including normalization, parameter ranges and the order of constants.

| Scope | Results | Source comparison |
| --- | --- | --- |
| All $n$ | Heat evolution, whole-space Schauder theory, positive-slope Monge–Ampère solvability | [Existence, items 1–3](ExistenceInputs.md) |
| $n\ge2$ | Relative volume and oscillation, parabolic Harnack, matrix-weighted $\bar\partial$, cylinder mean value, entropy Sobolev and the $W^{3,4n}$ estimate | [Existence, items 4–9](ExistenceInputs.md) |
| Convergence | Darvas path length, cscK minimality and uniqueness modulo automorphisms | [Convergence](LimitInputs.md) |
| Independent results | Orbit geodesics, length minimization, uniform convexity and contact-set restriction | [Projection and contact identity](LimitInputs.md) |
| Further elliptic estimates | Mixed measures, capacity, logarithmic moduli and smooth interior regularity | [Additional LCMA inputs](../LCMA/ExternalInputs.md) |

[Point extension](../Kahler/Dbar/ChartPointExtension.lean) follows from a formalized hyperplane extension theorem. The matrix-weighted estimate is a separate hypothesis. For the positive-slope equation a [separate Lean build](../scripts/solver/README.md) supplies the existence theorem. The two `_of_volume` entry points use the equivalent [real-volume equation](../Kahler/MongeAmpere/PositiveSlopeVolume.lean). The [real coordinate frame](../Kahler/MongeAmpere/RealVolumeFrame.lean) and [model metric](../Kahler/ModelMetric.lean) allow different model norms.

## Related results

- [Curvature continuation](Continuation/RicciContinuation.lean) extends a solution across a finite open endpoint if the scalar curvature defect stays bounded. Two-sided Ricci bounds suffice. The global existence theorem imposes no curvature bound along the trajectory.
- [Ordinary Hölder data](ShortTime/ClassicalInitialEquation.lean) and [local stability](ShortTime/ManifoldClassicalInitial.lean) use a strictly smaller exponent in the trajectory norm. The smooth theorem makes no claim of uniqueness for arbitrary weak flows.
- The [orbit projection](Stability/Projection/README.md) and exact contact identity have their own hypotheses. Neither is required for smooth global existence and convergence.

The source papers cover [local solutions, linearization and stability](https://arxiv.org/abs/1004.2663v3), [time weights in the density estimate](https://arxiv.org/abs/2610.34340v1), [pressure approximation and continuation](https://arxiv.org/abs/2603.19405v1), and [the elliptic estimates and global theorem](https://arxiv.org/abs/2612.44063v1).

## Reproduction

Run `sh scripts/verify.sh` in the repository root. Use `sh scripts/verify.sh --fresh` for a joint replay of all three mathematical roots and their dependencies from an empty kernel. [MainStatements](../scripts/MainStatements.lean) prints the predicates. [MainAudit](../scripts/MainAudit.lean) checks their order and their use in proof terms. Only `propext`, `Classical.choice` and `Quot.sound` are permitted as transitive axioms. Comparing the literature with the formal hypotheses remains a mathematical review.
