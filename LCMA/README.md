# Hölder estimates for the linearized complex Monge–Ampère equation

This library studies elliptic equations on families of Kähler metrics. The index $h$ can be any parameter. Nothing in `import LCMA` requires a time derivative, an evolution equation or a flow solution. Build the library from the repository root with `lake --wfail build LCMA`.

Section 4 of the [paper](../paper/Formalization-of-Pseudo-Calabi-Flow-in-Lean.pdf) covers weak solvability, moduli of continuity, sharp examples and super-potentials. The [pressure estimate](../PCF/Continuation/PressureModulus.lean) applies the uniform trace bound to the flow. The [external input review](ExternalInputs.md) identifies the additional hypotheses of the independent elliptic results.

```lean
import LCMA

#check Kahler.pointExtension_scaled
#check Kahler.ComplexCover.pointL2
#check LCMA.SmoothClass.estimates
#check LCMA.CoverEstimates.of_smooth
#check LCMA.UniformResolvent.traceEstimate
#check LCMA.UniformDecay.poissonHolder
```

## Guide to Section 4

Fix the background probability measure $\nu$ and write $\mu_g=\rho\nu$ and $L_g=\rho\Delta_g$. Normalize the solution by $\int u\,d\nu=0$ and impose the compatibility condition $\int f\,d\mu_g=0$ on the source. Fix the density bounds and the common constants before choosing a metric, source or scale. The constants $D$, $T$ and $C$ control smoothing, the trace barrier and continuous approximation, respectively.

| Section | Lean files | Result |
| --- | --- | --- |
| 4.1 | [Linearization](Linearization.lean) · [TraceRegularity](TraceRegularity.lean) | Directional derivative of the volume ratio, a common positivity interval and symmetry for the background volume. The classical estimate holds for $C^2$ solutions with exponent $\alpha\eta$ and coefficient $2(1+D)T$. |
| 4.2 | [Solvability](Solvability.lean) · [SourceRegularity](SourceRegularity.lean) · [WeakEstimates](WeakEstimates.lean) | Finite error at one scale implies the energy dual condition. For compatible sources, finite error at unit scale, vanishing error and power decay characterize bounded, continuous and Hölder solutions, respectively. |
| 4.3 | [DistanceCriterion](DistanceCriterion.lean) · [DistanceMoment](DistanceMoment.lean) | Tests by trace potentials, continuous functions and distance functions are equivalent. A diagonal first moment or the unit Lipschitz ball can replace the distance test without increasing the constant. |
| 4.4 | [BoundedMeasure](BoundedMeasure.lean) · [MixedApplications](MixedApplications.lean) | Uniqueness of the top power and first mixed measure for a bounded plurisubharmonic (PSH) potential. Smooth tests and Borel sets give equivalent domination tests. The least residual is $(\lvert f\rvert-A-KT_g)_+$. |
| 4.5 | [ConditionA](ConditionA.lean) · [LpEstimates](LpEstimates.lean) · [UniformLp](UniformLp.lean) · [PowerCorollaries](PowerCorollaries.lean) | Conversion of capacity units, all strictly subcritical exponents, pure and mixed sources, and truncation at each scale. |
| 4.6 | [CurveLog](CurveLog.lean) · [HigherLog](HigherLog.lean) · [MixedExample](MixedExample.lean) · [LogObstruction](LogObstruction.lean) | Logarithmic moduli on curves and in higher dimensions. The mixed condition is strictly weaker. Periodic tests on flat compact quotients rule out stronger exponents for any prescribed positive moment bound, even after changes on null sets. |
| 4.7 | [SuperEstimates](SuperEstimates.lean) · [SuperMetric](SuperMetric.lean) | Super-potential pairing, two-sided error bounds, the dual distance for a prescribed exponent and equality of optimal seminorms. The unique continuous representative realizes the finite optimal bound. |

### Starting from the source

On a manifold, [`PCF.Flow.manifold_lcma_sources`](../PCF/StaticEstimates/ManifoldSources.lean) gives `UniformSourceEstimates` for the whole family. For each admissible metric, solvability is equivalent to zero moving mean and continuity of the functional defined by $-\rho f$ on the background energy space. First solve $(1-L_g)z=-\rho f$. Testing against constants gives $\int z\,d\nu=0$, so the mean-zero Green operator $G=(-L_g)^{-1}$ yields $u=z+Gz$. Uniqueness holds in $L^2(\nu)$. Full support then gives pointwise uniqueness of continuous representatives.

- [`SourceEstimates.solve_trace`](TraceRegularity.lean) takes a compatible measurable source controlled by the trace and returns a unique continuous weak solution, an error bound at each scale and both norm bounds. It requires no prior estimate on a solution.
- [IntegrableData](IntegrableData.lean) solves for pure and mixed sources when $p>n$ and $p\ge 2$. In dimension $n\ge 2$ it also covers condition (A) and supercritical logarithmic moments. Only the integrability step uses boundedness of the trace on a single metric. The final coefficients are uniform over the family.
- The estimates for a given normalized weak solution also cover $1<p<2$ on curves, critical logarithmic moments and general mixed domination. A mean-zero $L^1$ source need not define a continuous functional on the energy space.
- The individual results specify when they need the positive-slope equation, elliptic regularity, mixed power comparison or capacity theorems. The [independent statement checks](../scripts/CheckEllipticStatement.lean) cover the smooth case of (4.1), inequality (4.2), a zero forcing bound and a nonzero constant source. [`UniformWeakEstimates.classical_trace`](TraceRegularity.lean) gives the $C^2$ version.

## Trace control

[`Family` and `TraceEstimate`](Trace.lean) specify the log volume ratio $F_h$, the inverse trace $T_h=\operatorname{tr}_{\omega_h}\omega_0$, the background mean and the solution relation. In the geometric setting assume $|F_h|\le B$, $\Delta_h u=f$, zero background mean for $u$ and $|f|\le K T_h$. The conclusion is

$$
\|u\|_\infty\le CK,\qquad |u(x)-u(y)|\le CK\,d(x,y)^\beta.
$$

Given $B$, choose $0<\beta<1$ and $C\ge0$ before specifying $h,u,f,K$. The [resolvent proof](Holder.lean) controls both the approximation error and the oscillation of the approximating function. `UniformResolvent.traceEstimate` uses $\beta=\alpha\eta$.

## Local estimates in higher dimensions

The [local barrier](Spatial.lean) uses the [point extension estimate](../Kahler/Dbar/ChartPointExtension.lean). For $a$ times Euclidean volume and a diameter bound $D>0$, the constant is $aD^{2n}(16\pi)^n$. It precedes the choice of domain, weight and extension point. The matrix-weighted $\bar\partial$ estimate remains an explicit hypothesis in the [dependency inventory](../PCF/Dependencies.md).

## Choosing an entry point

| Available data | Entry point |
| --- | --- |
| Smooth metrics in one Kähler class and geometric estimates | [SmoothFamily](SmoothFamily.lean) uses the [spatial estimates](Spatial.lean) in higher dimensions or the [surface embedding](SurfaceEmbedding.lean) on curves. |
| Trace bounds, oscillation decay and a shifted solver for a family | [ShiftedCover](ShiftedCover.lean) · [Cover](Cover.lean) · [Testing](Testing.lean) |
| A source controlled by the trace and uniform resolvent estimates | [Trace](Trace.lean) |
| A density-weighted Poisson equation with pointwise bounded source | [PoissonSmoothing](PoissonSmoothing.lean) |

The [standalone import check](../scripts/CheckLCMA.lean) imports only `LCMA`. The [pressure application](../PCF/Continuation/PressureModulus.lean) handles the change from background mean to moving mean on the PCF side.

## General sources and weak solutions

A [normalized weak solution](SourceError.lean) belongs to $W^{1,2}$ in each chart, has zero background mean and satisfies the equation against test functions with a source integrable for the moving volume. The following estimates start from such a solution. Fix $0<\lambda\le\rho\le\Lambda$ and the family constants before choosing the metric, source, decomposition and scale. The numbering below refers to [Tian and Zheng](https://arxiv.org/pdf/2612.44063v1).

| Reference | Entry point and hypotheses |
| --- | --- |
| Proposition 5.9 | [`ChartResolvent.distanceCriterion`](DistanceCriterion.lean) proves the equivalence of trace potentials, moduli for continuous functions and tests by all distance functions. The general version allows varying cohomology classes and takes a shifted resolvent on each metric. |
| Corollary 1.8(i) | [`boundedPower`](BoundedPower.lean) gives an essential bound for a bounded relative PSH potential. [`continuousPower`](PowerCorollaries.lean) gives a bound, a modulus and a Hölder estimate of exponent $\alpha\eta\gamma/2$ on the same continuous representative when the continuous potential is $\gamma$-Hölder, $0<\gamma\le1$. |
| Corollary 1.8(ii) | [`conditionA`](ConditionA.lean) uses common capacity control for $F=\lvert r\rvert^n/\lVert r\rVert_n^n$ with $0<\lVert r\rVert_n$. Passing from probability volume to exterior volume of mass $V$ and changing capacity units gives parameters $VA/2^n$ and $h(2y)$. |
| Claim 5.12 | [`truncation`](PowerCorollaries.lean) permits a new potential and residual at each scale. The constant is $\max(\Lambda,T,cT,c)$ with $c=\Lambda^{1/n}/n$. The limits $t A(t)\to0$ and $B(t)(1+\operatorname{osc}\psi_t)\to0$ yield a continuous representative. |
| §5.3.5 | [`square_example`](MixedExample.lean) constructs a product of elliptic curves with periods $8,8i$ in every complex dimension $n\ge2$. The relative PSH potential is Lipschitz and the mixed density is $n+f$ with $f\in L^1\setminus L^n$. No finite measure dominates the $n$th power of the residual in an admissible decomposition. |
| Proposition 5.24 | [`proposition_5_24`](LogTorus.lean) verifies centering, weak derivatives and the weak equation on a flat compact quotient of real dimension $2n$ with $n\ge2$. For $m=n-1$ the solution is essentially unbounded. For $m>n-1$ and every $\gamma>(m-n+1)/n$, the quantity $\log(e/d)^\gamma\Omega_u(d)$ tends to infinity as $d\downarrow0$. |

### Top powers of bounded discontinuous potentials

[Decreasing regularization](BoundedRegularization.lean) uses the positive-slope Monge–Ampère equation. The [probability top power](BoundedMeasure.lean) is the common weak limit of all smooth decreasing approximations. To prove uniqueness for two sequences decreasing to the same function, choose two endpoints above both sequences whose difference is a positive multiple of a test function. Compare energy difference quotients along two segments from the same starting point. The unknown starting average cancels. Each segment contributes error at most $M(1-(1-t)^n)$, where $M$ bounds the difference between the endpoint and the starting point. First pass to the energy limit at fixed $t$, then let $t$ tend to zero. Dinew's comparison enters only in higher dimensions when passing from top-power domination to mixed domination.

## Linearized super-potentials

[Smooth test potentials](SuperTest.lean) have zero background mean and satisfy $1+L_\omega v\ge0$. The [correspondence with smooth probability densities](SuperTest.lean) and the [resolvent pairing](SuperPair.lean) give the two identities of [Proposition 5.27](SuperPotential.lean) and the comparison

$$
E_f(t)\le D_f(2t)\le4E_f(t)\qquad(t>0).
$$

The suprema and errors take values in the extended nonnegative reals, so the comparison also applies to unbounded solutions. For the $L^1$ distance, [Corollary 5.29](SuperCriterion.lean) distinguishes boundedness, uniform continuity and Hölder continuity of some positive exponent. The forward exponent is $\beta\eta/2$ and the reverse exponent is $\alpha\sigma$.

For a prescribed $0<\gamma\le1$, use the [dual distance in (5.49)](PrescribedExponent.lean). Each $K\ge0$ bounds the Hölder seminorm of the solution exactly when it bounds the Lipschitz constant of the super-potential. Taking infima gives equality of the best constants. The reverse implication [recovers the representative from probability averages](HolderRecovery.lean) without assuming continuity of $u$.

The [family estimates](SuperEstimates.lean) retain the same density range and all the original constants. Surjectivity onto smooth densities requires smooth interior regularity for a single elliptic equation. The [chart argument](SmoothElliptic.lean) reduces this to a theorem on Euclidean balls.

The [manifold theorem](../PCF/StaticEstimates/ManifoldSuperPotential.lean) adds only static literature inputs to the solver on a finite atlas. It is available through `import PCF.StaticEstimates`.
