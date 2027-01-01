# From the initial metric to exponential convergence

The [main theorem](Flow/ManifoldTheorems.lean) constructs a metric path $m$ and a normalized potential $U$ before introducing the convergence hypotheses. The limit statement concerns those same $m,U$. To follow these witnesses through the proof, start with `global_and_limit` in [MetricProblem](Flow/MetricProblem.lean). For the short argument ruling out finite lifetime, see [`long_time_of_density`](Continuation/LongTime.lean).

## 1. Local solutions

The [metric equation](Equation/MetricEquation.lean) and the [potential equation](Equation/Pressure.lean) describe the same velocity. Write $\omega_0$ for the background form and $F$ for the log volume ratio. Normalize the pressure $P$ to have zero mean in the moving volume. On the zero Aubin–Mabuchi energy slice, the equations are

$$
\Delta_\varphi P=\bar S-\operatorname{tr}_{\omega_\varphi}\operatorname{Ric}(\omega_0),
\qquad
\partial_t U=F+P-\langle F\rangle_{\omega_\varphi}.
$$

The [pressure normalization](Equation/PressureGauge.lean) fixes the additive constant. The [change of sign and mean](Equation/Poisson/CoverPressure.lean) gives the convention used by the local solver. Together these identities yield $\Delta_\varphi\partial_t U=\bar S-S_\varphi$. The [mixed powers formula](Equation/MixedEnergy.lean) fixes the energy normalization of both the potential and its limit.

The [linear inverse estimate](Linearization/InverseEstimate.lean) controls the nonlocal term in the evolution equation. [Local existence](ShortTime/Existence.lean) gives a common lifespan for nearby initial data. [Uniqueness on overlaps](ShortTime/Cauchy.lean) lets us glue these local solutions into a [maximal solution](ShortTime/MaximalSolution.lean).

## 2. Excluding a finite maximal time

Suppose the maximal time $T$ is finite. All estimates take place on $[0,T)$ and require no value of $U$ at $T$.

1. [Density moments](C0Estimate/CoverDensityMoments.lean) give [zeroth-order bounds on the potential and pressure](C0Estimate/CoverZeroth.lean). The [waiting-time estimate](C0Estimate/CoverWaiting.lean) then bounds $F$ pointwise. For $t\ge T/2$ use the window $[t-T/2,t]$ with waiting time $T/4$. Combining this with compactness on $[0,T/2]$ gives [`Estimates.finite_density`](Continuation/LongTime.lean).
2. The [LCMA library](../LCMA/README.md) bounds solutions of Poisson equations whose sources are controlled by the trace. The [pressure modulus](Continuation/PressureModulus.lean) applies this theorem to $P$. One Hölder exponent and one constant work for the whole family.
3. [Pressure approximation and gradient estimates](W1pEstimate/README.md) yield interior $W^{1,p}$ bounds for $F$. The global existence proof uses the common modulus of continuity. A second argument treats small $F$ independently.
4. [Comparison of the moving and background metrics](W1pEstimate/Static/Comparison.lean) and the [elliptic estimate for the potential](Continuation/PotentialEstimate.lean) give a [uniform interior $C^{2,\alpha}$ bound](Continuation/W1pToC2Alpha.lean). The [restart criterion](Continuation/RestartCriterion.lean) now gives a local solution starting before $T$ and extending beyond it. [Uniqueness on the overlap](Continuation/LongTime.lean) contradicts maximality.

The [finite-time estimates](Flow/FiniteTimeEstimates.lean) use one probability volume convention and one pressure model. This completes the construction of the [global solution](Flow/Unified.lean) without properness.

A separate [curvature criterion](Continuation/RicciContinuation.lean) starts from $|\bar S-S_t|\le L$. It gives $|F(t,x)-F(0,x)|\le Lt$ and then uses steps 2–4. A two-sided Ricci bound $-K g_t\le\operatorname{Ric}_t\le K g_t$ permits $L=|\bar S|+nK$. Higher-order bounds are uniform on $[s,T)$ for $s>0$. The [continuation tests](../scripts/CheckContinuation.lean) cover a nondifferentiable endpoint and a negative Einstein constant.

## 3. Convergence along the same trajectory

| Step | Role in the proof | Lean sources |
| --- | --- | --- |
| Higher regularity | Control all derivatives of the potential and velocity after a common positive waiting time. | [Schauder bootstrap](CkAlphaEstimate/SchauderBootstrap.lean) · [Uniform restart](CkAlphaEstimate/RestartSmoothing.lean) |
| Properness modulo automorphisms | Turn control of the orbit distance into uniform bounds on time windows, with one pullback per window. | [Orbit distance](Properness/FormProperness.lean) · [Time windows](Properness/Windows.lean) |
| Compactness | Select times when the Dirichlet energy of the velocity tends to zero. Curvature estimates and compactness then give a cscK cluster point in the pulled-back coordinates. | [Energy variation](Dissipation/CoverEnergyVariation.lean) · [Cluster point](Convergence/Limit.lean) |
| Local stability | Use a spectral gap to control the velocity and upgrade a close return to convergence of the whole forward tail. | [Spectral criterion](Stability/SpectralCriterion.lean) · [Local stability](Stability/LocalStability.lean) |
| Original coordinates | Undo a single fixed pullback and bound the covariant norms of the metric and normalized potential, including the compact initial interval. | [Original coordinates](Flow/OriginalProblem.lean) · [Covariant derivatives](Convergence/CovariantLimit.lean) · [Initial interval](Convergence/InitialLimit.lean) |

The [final statement](Flow/ManifoldTheorems.lean) chooses a single exponential rate before the derivative order. Only the multiplicative constant depends on that order. The [external hypotheses](Release.md) are expanded separately for [curves](Flow/CurveTheorems.lean) and [higher dimensions](Main.lean). The [literature review](LimitInputs.md) describes the three additional comparisons used for convergence.

## 4. Projection onto the cscK orbit

The [separate projection theorem](Projection.lean) supplies a nearest potential, continuity, spatial estimates, bounds on automorphisms and a low-energy estimate after recentering. The [projection guide](Stability/Projection/README.md) explains why the potential is unique even when the lift is not. This branch shares positive-time estimates with the stability argument above.

## Initial regularity, density moments and contact sets

Import `PCF.Applications` for the following results. Each theorem lists its own additional assumptions. Continuation of a smooth solution uses only domination on the contact set.

| Statement | Lean entry point |
| --- | --- |
| Finite-time density moments for every real $p>1$, with $A$ fixed before $p$ | [`manifold_volume_form`](C0Estimate/ManifoldMoments.lean) |
| Under properness, one sequence of automorphisms for the translated windows works for all $p>1$. Each moment bound may depend on $p$. | [`manifold_window_moments`](C0Estimate/ManifoldMoments.lean) |
| Exact measure identity (6.20) for both signs of the obstacle, using a separate restriction theorem | [`ContactEstimates.contact_eq`](C0Estimate/ContactCorollary.lean) |
| Ordinary $C^{2,\alpha}$ initial potentials, right derivative at zero, exponential normalization of the pressure and convergence of the same scalar solution | [`manifold_classical_flow`](ShortTime/ClassicalInitialEquation.lean) |
| Smooth dependence for short times and stability near a cscK metric | [`manifold_classical_short_time` and `manifold_classical_stability`](ShortTime/ManifoldClassicalInitial.lean) |

For ordinary Hölder data, assume $0<\alpha<1$ and positivity of the perturbed form. Choose $0<\beta<\alpha$ and then $q>2n$ with $\beta<1-2n/q$. The data carry the ordinary $C^{2,\alpha}$ norm. The trajectory is continuous in the little Hölder space $h^{2,\beta}$. The local example $f''(x)=|x|^\alpha$ [rules out the same-exponent embedding](../Kahler/HolderSpaces/ClassicalHolderEndpoint.lean). This obstruction concerns the embedding argument alone.

For static manifold results, import `PCF.StaticEstimates`. The [weak solution estimates](StaticEstimates/StaticLCMA.lean) and [linearized super-potentials](StaticEstimates/ManifoldSuperPotential.lean) share a projected Poisson solver.
