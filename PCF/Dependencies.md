# Dependencies and mathematical assumptions

The [main theorems](Main.lean) separate the construction of the flow from its convergence. This guide identifies the Lean results used in each argument and the [literature hypotheses](Release.md) that remain explicit. The comparison covers the linked revisions of public GitHub projects, the [mathlib documentation](https://leanprover-community.github.io/mathlib4_docs/), the [Lean community archive](https://leanprover-community.github.io/archive/) and [Reservoir](https://reservoir.lean-lang.org/).

For a statement-by-statement review, see [long-time existence](ExistenceInputs.md), [convergence, projection and contact sets](LimitInputs.md) and [independent LCMA results](../LCMA/ExternalInputs.md).

## Build and verification

The [Lake configuration](../lakefile.toml) and [manifest](../lake-manifest.json) pin two direct dependencies.

| Dependency | Revision | Use |
| --- | --- | --- |
| [mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) | Lean and mathlib 4.37.1 | Differential geometry, calculus, distributions, measures, matrices and functional analysis |
| [l2-extension-lean](https://github.com/callitanything/l2-extension-lean/tree/47deb42832d3d83cd31797814ad262438bfa878f) | `47deb42832d3d83cd31797814ad262438bfa878f` | Ohsawa–Takegoshi extension, plurisubharmonicity criteria and selected TauCeti and PaperLib modules |

The extension library targets Lean 4.37.0 upstream. This project builds the required modules from source under Lean 4.37.1. Keeping the manifest avoids introducing conflicting versions of the [two bundled libraries](https://github.com/callitanything/l2-extension-lean/blob/47deb42832d3d83cd31797814ad262438bfa878f/vendor/README.md).

```sh
sh scripts/verify.sh
```

The [independent import test](../scripts/CheckLCMA.lean) imports only LCMA. The [main proof audit](../scripts/MainAudit.lean) traces the existence proof to the upstream extension theorem, checks the order of hypotheses in the public statements and inspects the axioms used by local declarations. Further proof checks cover the Levi form, the Hessian test at an extremum, positive definite matrix factorization and the beta integral.

## From hyperplane extension to LCMA

Fix the complex dimension $n$, a Euclidean diameter bound $D>0$ and a coordinate measure $d\nu=a\,dV$ with $a>0$. Let $U$ be a domain of diameter at most $D$ admitting a smooth plurisubharmonic (PSH) exhaustion. For any continuous PSH weight $\Phi$ on $U$ and any $q\in U$, there is a holomorphic function $g$ with $g(q)=1$ and

$$
\int_U |g|^2 e^{-\Phi}\,d\nu
\le aD^{2n}(16\pi)^n e^{-\Phi(q)}.
$$

Here $dV$ is the pushforward of real Lebesgue measure on complex Euclidean space to the function coordinates used by Lean. Any fixed additive Haar measure is a positive multiple of this measure. The coefficient is fixed before $U,\Phi,q$.

1. The [PSH criterion](../Kahler/Pluripotential/ExtensionPSH.lean) solves the Dirichlet problem on disks in complex lines to pass from harmonic comparison to the upstream circle submean inequality. It preserves the compact sublevel sets of the exhaustion.
2. The [zero-dimensional slice](../Kahler/Dbar/ExtensionSlice.lean) uses the upstream [unit-diameter hyperplane theorem](https://github.com/callitanything/l2-extension-lean/blob/47deb42832d3d83cd31797814ad262438bfa878f/KahlerExtension/OhsawaTakegoshi/NormalSolver.lean#L625) and [iterated extension](https://github.com/callitanything/l2-extension-lean/blob/47deb42832d3d83cd31797814ad262438bfa878f/KahlerExtension/OhsawaTakegoshi/Flag.lean#L58). The slice has volume one. Start with the constant function one on it. Each added complex dimension contributes a [factor of $16\pi$](https://github.com/callitanything/l2-extension-lean/blob/47deb42832d3d83cd31797814ad262438bfa878f/KahlerExtension/OhsawaTakegoshi/FrameConcentration.lean#L29).
3. The [coordinate and volume change](../Kahler/Dbar/ChartPointExtension.lean) transports the domain, weight, holomorphic function and integral through the same complex linear isomorphism. [Rescaling](../Kahler/Dbar/WeightedPointExtension.lean) contributes $D^{2n}$ from the real dimension.
4. The [local LCMA estimate](../LCMA/Spatial.lean) applies `Kahler.ComplexCover.pointL2` directly. The higher-dimensional theorem no longer takes `DemaillyPoint` after `LiYauReference`. The logarithmic pole denominator in `DemaillyPointAt` belongs to a stronger optional estimate. The matrix-weighted $\bar\partial$ estimate remains a separate hypothesis.

```lean
import Kahler.Dbar.ChartPointExtension

#check Kahler.pointExtension_scaled
#check Kahler.ComplexCover.pointL2
#print axioms Kahler.ComplexCover.pointL2
```

## Shared geometry and analysis

| Reused result | Local interface and conventions |
| --- | --- |
| [TauCeti Levi form](https://github.com/callitanything/l2-extension-lean/blob/47deb42832d3d83cd31797814ad262438bfa878f/vendor/TauCeti/Analysis/Complex/LeviForm/Basic.lean#L129) | The [matrix pairing](../Kahler/UpperClassical.lean) identifies $v^T H\bar w$ with $L(w,v)$, conjugate-linear in the first argument. The [real metric](../Kahler/ComplexHessianForm.lean) is $2\operatorname{Re}L(w,v)$. Each complex derivative contributes $1/2$. The [chart Laplacian](../Kahler/ChartLaplacian.lean) uses the [same real second derivative](../Kahler/ComplexHessianMap.lean). |
| [Real Hessian test](https://github.com/callitanything/l2-extension-lean/blob/47deb42832d3d83cd31797814ad262438bfa878f/vendor/TauCeti/Analysis/Calculus/DerivativeTest.lean#L133) | At a [local minimum](../Kahler/LocalMinimum.lean), differentiability in a neighborhood and a second derivative at the point give nonnegative second directional derivatives. The [parabolic penalty](../Kahler/EuclideanMaximum.lean) uses the same test. |
| [Levi-Civita connection](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/LeviCivita.html) | The [Hessian trace](../Kahler/HessianTrace.lean), [Koszul formula](../Kahler/ChartKoszul.lean) and [Ricci tensor](../Kahler/IntrinsicRicci.lean) use metric compatibility and the torsion-free property from mathlib. |
| Integration and weak derivatives | [Chart measures](../Kahler/ChartMeasure.lean) use the Jacobian change of variables. [Integration by parts](../Kahler/IntegrationByParts.lean) uses directional derivatives. The [weak equation](../Kahler/Dbar/DbarDistribution.lean) uses mathlib's distributional derivatives. |
| PDE and functional analysis | The [Bochner calculation](../Kahler/Bochner.lean) expresses the Laplacian in an orthonormal basis. [Mollification](../Kahler/Mollify.lean) uses differentiation of compactly supported convolutions and approximation bounds. The [shifted operator](../Kahler/ShiftedFredholm.lean) uses the Fredholm alternative for compact operators. |
| Positive definite matrices and integrals | [Normalized frames](../Kahler/SimultaneousFrame.lean) use an invertible Gram factorization of strictly positive elements. The [Bernstein integral](../Kahler/BernsteinIntegral.lean) uses beta and gamma function identities. |

## Comparison with other Lean projects

The [smooth flow theorem](Release.md) lists the sources of its hypotheses. The [equivalences by dimension](Flow/ReferencesByDimension.lean) specify which ones are active. The positive-slope solver has a separate Lean implementation. For the remaining entries, the linked results would require further work to establish the predicates used here.

| Required result | Scope of the available formalization |
| --- | --- |
| [Positive-slope Monge–Ampère equation](../Kahler/MongeAmpere/PositiveSlopeEquation.lean) | [Calabi–Yau](https://github.com/wxkj99/calabi-yau/blob/91b1ddf000c7028bc42ae6102eba0e2042eb37ff/Comparator/Challenge.lean#L49-L55) prescribes a normalized density $e^F$. Here the density $e^{F+k\psi}$ depends on the unknown, for arbitrary smooth $F$ and every $k>0$. [MAKH's solver](https://github.com/YijieMiao/AlmostHermitianMA-Lean/blob/fcbe2e3cb1556454cc6346fcf4466dfc6b2ba100/DiniEndpoint/ABAUXSolve.lean#L101-L111) covers this case. The [isolated build](../scripts/solver/README.md) derives `YauEquation` from it. |
| [Heat evolution](../Kahler/Heat/RiemannianHeat.lean) and [Harnack inequality](../Kahler/Heat/RiemannianHarnack.lean) | The [heat semigroup](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Analysis/Heat/Smoothing/Scalar/HeatFlow.lean#L2431) needs a translation to the completed volume, real Laplacian, smoothness for positive time and strong $L^2$ initial trace used here. The [nonnegative Ricci case](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Analysis/Parabolic/Harnack/LiYauHarnack.lean#L448) gives $K=0$. The flow allows $\mathrm{Ric}\ge -K g$. |
| [Ball estimates](../Kahler/RiemannianBalls.lean) and [cylinder mean value](../Kahler/Heat/CylinderMean.lean) | [Bishop–Gromov comparison](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Comparison/Volume/BishopGromovNonpositiveLocal.lean#L634-L649) addresses the volume ratio. We also need the specified exponential constants, a local $L^1$ Poincaré bound on the doubled ball and Li–Schoen's estimate on a product cylinder. |
| [Parabolic problem with zero initial data](../Kahler/Parabolic/ParabolicSchauderReference.lean) | The [classical Schauder estimate](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Analysis/Parabolic/Euclidean/Nondivergence/ClassicalSchauder.lean#L546) starts with a solution. Here existence is required for jointly uniformly continuous forcing with a uniform spatial Hölder bound. |
| [Weighted $\bar\partial$](../Kahler/Dbar/WeightedDbarVolume.lean) | The [Euclidean scalar-weight theorem](https://github.com/callitanything/l2-extension-lean/blob/47deb42832d3d83cd31797814ad262438bfa878f/vendor/PaperLib/Analysis/SeveralComplexVariablesDbar/PseudoconvexHormander.lean#L325-L338) uses $c(z)I$ and $\lvert G\rvert^2/c(z)$. For a curvature lower bound $\delta A(z)$ we need the dual norm induced by $A(z)^{-1}$ and the factor $1/\delta$. |
| [Entropy Sobolev inequality](../Kahler/Sobolev/EntropySobolevReference.lean) and [$W^{3,q}$ estimate](../Kahler/MongeAmpere/W3Reference.lean) | The [compact Sobolev theorem](https://github.com/wxkj99/calabi-yau/blob/91b1ddf000c7028bc42ae6102eba0e2042eb37ff/CalabiYau/Geometry/Kahler/Sobolev/Compact.lean#L24) fixes the metric. Here a uniform constant must work for a family controlled by entropy. The third-order estimate separately requires a common constant for $q=4n$ once the background and a $W^{1,q}$ bound are fixed. |
| [Path length lower bound](../Kahler/PathDistance/D1PathBound.lean), [minimality](../Kahler/Energy/CscKMinimum.lean) and [uniqueness modulo automorphisms](../Kahler/Energy/CscKUniqueness.lean) | [WeightedYTD's distance](https://github.com/david44hello/paper_weighted_extremal_metrics_kahler_classes/blob/f259b0441c536e25c9094a833411fb4eb9f3e744/lean/WeightedYTD/Defs/Metric.lean#L211-L237) concerns torus-invariant potentials. We need a bound for general smooth paths and two static results for constant scalar curvature Kähler (cscK) metrics. All three enter the main theorem at convergence. The separate time-window estimate also uses the path bound. |

### Quantifiers and normalizations

- **Heat and geometry.** Curves require real heat evolution on the background alone. In higher dimensions, [`SpatialInputs`](../LCMA/Spatial.lean) combines ball comparison, heat evolution and Harnack, matrix-weighted $\bar\partial$ and the cylinder mean value estimate. Heat evolution applies separately to every smooth metric on the same ball atlas. The continuous datum lies in $L^2$ for completed, unnormalized Riemannian volume. We use smoothness and the heat equation at positive times and a strong $L^2$ initial trace. Harnack requires strict positivity. The cylinder constant precedes the metric, Ricci bound, closed interval, center and test function. Both faces have measure zero and lie at distance at least five from the center of the unit ball.
- **Weighted forms.** [Demailly, Corollary 5.3](https://www-fourier.univ-grenoble-alpes.fr/~demailly/manuscripts/trieste.pdf#page=33) uses a connected domain with smooth PSH exhaustion, the trivial line bundle, a smooth Kähler form $\omega=i\partial\bar\partial P$ and a $C^2$ weight $\varphi$ with $2i\partial\bar\partial\varphi\ge\delta\omega$, $\delta>0$. For a distributionally closed $(n,1)$-form of finite weighted energy, the factor for the squared norms is $1/\delta$. Both energies use $e^{-2\varphi}\omega^n/n!$. [Locally integrable singular weights](../Kahler/Dbar/SingularMetricEstimate.lean) and their [coordinate conversion](../Kahler/Dbar/SingularChartEstimate.lean) are optional for direct treatment of logarithmic poles.
- **Parabolic estimates.** [Lunardi, Theorem 5.1.4(iv)](https://doi.org/10.1007/978-3-0348-0557-5_6) takes an autonomous, real symmetric, uniformly elliptic matrix on $\mathbb R^{2n}$ with bounded $\beta$-Hölder coefficients. One constant per matrix works for every jointly uniformly continuous forcing with uniformly bounded spatial $C^\beta$ norm. On $[0,1]$ it bounds the sum of the spatial $C^\beta$ norms of the second spatial derivatives of a bounded classical solution with zero initial data. The equation holds for $0<t\le1$. The smooth theorem takes $\beta=1/4$ and on curves also $1/2$.
- **Higher-dimensional estimates.** The [entropy Sobolev theorem](https://arxiv.org/pdf/2612.34995v1#page=2) fixes a background of unit top-power mass, $s=2n$ and $\chi=1+1/(2n)$. Choose a constant after the entropy bound and before the moving metric and real $C^1$ test. Entropy is $\int|\log\rho|^s\,d\mu$ for the moving probability volume $\mu$ with strictly positive density $\rho$ relative to the unit background. No common lower bound on $\rho$ is needed. The mixed intersection factor remains explicit. The [third-order estimate](https://arxiv.org/pdf/1004.0543v2#page=14) fixes the background, $q=4n$ and $K>0$ before choosing $L$. For smooth mass-compatible data admitting a normalized solution and satisfying $\|F\|_{W^{1,q}}\le K$, one mean-zero solution satisfies $\|\varphi\|_{W^{3,q}}\le L$. Uniqueness transfers this bound to the given solution.
- **Backgrounds and convergence.** Both dimension ranges use the positive-slope equation on the two signed Ricci backgrounds in the ball refinement. Higher dimension also uses it on the background itself. The [Darvas bound](https://arxiv.org/pdf/1409.2072v2#page=25) rescales the original form to unit volume. One $C>1$ works for every smooth path from $u$ to $v$. The sum of the $L^1$ norms of $u-v$ in the two endpoint measures is at most $C$ times the path length. [Minimality and uniqueness modulo automorphisms](https://arxiv.org/pdf/1405.0401v3#page=3) use the original form. [Properness](../Kahler/FormProper.lean) requires a common lower bound for the Mabuchi energy on the zero Aubin–Mabuchi energy slice and divergence of that energy whenever the $d_1$ orbit distance tends to infinity.

## Independent estimates for the flow

### Density moments and contact sets

- [Real-order density moments](C0Estimate/ManifoldMoments.lean) start with a smooth solution on the zero-energy slice. The inputs are heat evolution on the background, Lunardi's theorem at $1/4$ and the two penalty equations. The background fixes a decay rate $A>0$. For each real $p>1$, fix $T$ and upper bounds for the initial $J+\mathrm{Ent}$ and $\log\int e^{p(F_0-AU_0)}d\mu_b$. One bound then controls $\int e^{pF_t}d\mu_b$ for every such solution and all $0\le t<T$.
- [Time windows modulo automorphisms](Properness/WindowTransfer.lean) require a global zero-energy solution, the distance comparison and properness. Choose one sequence of automorphisms before choosing the constants for each $p>1$. The same automorphism works throughout each closed window $[j,j+2]$.
- [Equality on the contact set](C0Estimate/ContactCorollary.lean) is a separate conclusion. The moment estimates and main flow proof use [measure domination from the penalty equations](../Kahler/Pluripotential/EnvelopeDomination.lean). Exact equality additionally uses [Di Nezza–Trapani, Theorem 1](https://arxiv.org/pdf/1912.12720#page=2) in the [restriction formula](../Kahler/ContactRestriction.lean) on the chosen background. The obstacle is $C^2$ with bounded weak Laplacian. For a continuous relative PSH potential below it, the two measures agree when restricted to their coincidence set.

### Initial regularity and stability

[Short-time existence](ShortTime/ManifoldStrong.lean) and its [ordinary Hölder version](ShortTime/ManifoldClassicalInitial.lean) require only the background heat result on the ball atlas and Lunardi's theorem at exponent $\beta$. The initial potential defines a positive definite perturbation. Both gauges admit a common positive lifespan in the little Hölder space $h^{2,\beta}$. For ordinary $C^{2,\alpha}$ data, choose $0<\beta<\alpha<1$. The path and its velocity depend smoothly on the initial data. An [endpoint example](../Kahler/HolderSpaces/ClassicalHolderEndpoint.lean) rules out the embedding into the little Hölder space at the same exponent.

For the [global scalar equation with ordinary Hölder data](ShortTime/ClassicalInitialEquation.lean), choose $q>2n$ with $\beta<1-2n/q$ before supplying `GlobalReferences`. In higher dimensions, the third-order estimate uses this $q$. On curves the second Lunardi exponent is $1-2/q$. The pressure satisfies $\int e^{P_t}d\mu_b=1$. The global solution is chosen before the convergence comparisons and properness. Local stability near a given cscK metric requires no properness assumption.

The [orbit projection](Stability/Projection/README.md) uses [three additional geodesic results](../Kahler/PathDistance/MabuchiReferences.lean) for uniqueness of the projection and the Pythagorean inequality. The main smooth flow proof is independent of this branch.

## Static LCMA estimates

The [manifold theorem](StaticEstimates/StaticLCMA.lean) `manifold_lcma` takes `LCMAReferences` on the original atlas. Every dimension uses Lunardi's theorem at $1/2$. Curves also use background heat evolution. Higher dimensions require `SpatialInputs`, the entropy Sobolev inequality on the unit background and the positive-slope equation on the background. This theorem needs no trajectory, penalty equation or third-order estimate.

For a [given weak solution](../LCMA/SourceError.lean), $u$ belongs to $W^{1,2}$ in charts and has mean zero for the background probability measure $\mu_b$. Integrability of $f$ and the weak equation use the moving probability volume. Fix the density bounds $0<\ell\le\omega_g^n/\omega_b^n\le\Lambda$ before choosing constants common to all smooth metrics in the class, sources and solutions.

### Domination by Monge–Ampère measures

[Domination by top powers of bounded potentials](../LCMA/BoundedPower.lean) allows discontinuous relative PSH potentials. Their probability top power is the common weak limit of all smooth decreasing approximations. The positive-slope equation gives [decreasing regularization](../LCMA/BoundedRegularization.lean). The [unique measure](../LCMA/BoundedMeasure.lean) is constructed by [monotone energy limits and difference quotients](../Kahler/Pluripotential/DecreasingMeasure.lean) even for discontinuous limits.

In higher dimensions, `BoundedDinew` specializes [Dinew, Theorem 5.1](https://arxiv.org/pdf/0705.0974v1#page=11) to smooth background volume, one bounded potential, one smooth potential and $k=1$. On curves the top power suffices. General bounded potentials yield an essential supremum bound. For continuous auxiliary potentials the [continuous mixed inequality](../LCMA/MixedPower.lean) and [conversion from top powers](../LCMA/PowerSource.lean) give [moduli of continuity and Hölder bounds](../LCMA/PowerCorollaries.lean).

### Capacity and integrability

[Condition (A)](../LCMA/ConditionA.lean) applies to residuals with $0<\|r\|_n<\infty$. Following [Definition 5.10](https://arxiv.org/pdf/2612.44063v1#page=51), take a strictly pseudoconvex chart cover, a common capacity bound and smooth strictly positive approximations converging in $L^1$ to $|r|^n/\|r\|_n^n$. Only the limit must be normalized. No common positive lower bound is imposed on the approximations. Each chart carries a local measure operator, which can be supplied by the [local top-power theorem](../Kahler/Pluripotential/LocalContinuousWedgeProduct.lean). [Kołodziej, §2.3 and Theorem 2.4.2](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6558-11511_2006_Article_BF02392879.pdf#page=13) supplies a continuous solution and an oscillation bound. Fix the cover and capacity data before selecting the bound, then vary the density.

For [sources with $p>n$](StaticEstimates/ManifoldLp.lean), [Kołodziej's $L^r$ case](../Kahler/ContinuousDensitySolve.lean) uses $r>1$, total mass $V=\int\omega_b^n$ and an $r$-th moment at most $2^r V$. Here too, the oscillation bound precedes the density. Both applications require the continuous mixed inequality in higher dimensions.

### Logarithmic moduli

- [Curves](StaticEstimates/ManifoldCurveLog.lean) need Li–Yau for the fixed background. A logarithmic moment of order $m>1$ yields exponent $m-1$. At $m=1$ the theorem gives a continuous representative.
- [Higher dimensions](StaticEstimates/ManifoldHigherLog.lean) use local Bedford–Taylor top powers in projected complex dimension $n-1$, [sublevel comparison and support of relative extremal measures](../Kahler/RelativeReferences.lean), [zero capacity of the upper regularization gap](../LCMA/DomainAverage.lean), [maximality on connected domains](../Kahler/DomainMaximal.lean) and [weighted monotone convergence](../Kahler/WeightedBedfordTaylor.lean). Lean proves [truncation of competitors that can take the value $-\infty$](../Kahler/MaximalTruncation.lean) and [passage from connected components to arbitrary open sets](../Kahler/ConnectedMaximal.lean). These inputs yield the geometric mean volume bound. For logarithmic moment order $m>n-1$ the exponent is $(m-n+1)/n$.

### Linearized super-potentials

[Linearized super-potentials](StaticEstimates/ManifoldSuperPotential.lean) use [Gilbarg–Trudinger, Theorem 6.17](https://link.springer.com/book/10.1007/978-3-642-61798-0) in its [Euclidean ball formulation](../Kahler/SmoothInterior.lean). A real symmetric matrix field is continuous, bounded and uniformly positive definite on the closed ball and smooth in its interior. If a $C^2$ function satisfies $\sum a^{ij}D_{ij}u=cu-f$ with $c\in\mathbb R$ constant and $f$ smooth, then $u$ is smooth in the open ball. The [weight and ellipticity bound](../Kahler/SmoothLaplace.lean) and [specialization to the volume ratio](../LCMA/SmoothElliptic.lean) are proved in Lean. No boundary condition or uniform ellipticity ratio across metrics is required.

### Normalization and scope of the estimates

The [capacity conversion](../LCMA/ConditionA.lean) multiplies the relative capacity $c$ by $2^n$ and probability volume by $V$. For an initial profile $Ac/h(c^{-1/n})$, the new parameters are $A'=VA/2^n$ and $h'(y)=h(2y)$. Returning to the convention $i\partial\bar\partial$ doubles both the auxiliary potential and the oscillation bound.

[Strictness of mixed control](../LCMA/MixedExample.lean) and [sharp examples for the logarithmic exponents](../LCMA/LogTorus.lean) are proved directly on flat quotients without capacity or mixed inequality hypotheses. The matrix definitions for smooth regularity come from the [interior elliptic moment estimate](../Kahler/InteriorLpReference.lean). The super-potential theorem requires no additional $L^p$ estimate from Gilbarg–Trudinger, Theorem 9.11.

The [criterion using trace, modulus and distance tests](../LCMA/DistanceCriterion.lean) follows independently once a Poisson solver is available for each metric. The smooth flow proof uses the [pressure estimate under trace control](Continuation/PressureModulus.lean).

## Compatibility with the positive-slope solver

For every $s>0$ and smooth real $F$, the required equation is

$$
(\omega+i\partial\bar\partial v)^n=e^{F+s v}\omega^n,\qquad
\omega+i\partial\bar\partial v>0.
$$

1. The [projected Hessian](../Kahler/ProjectedHessian.lean) equals the fundamental form of the complex Hessian in holomorphic coordinates. Compute it by taking the exterior derivative of $-dv\circ J$, projecting to type $(1,1)$ and dividing by two. The complex structure and potential need only agree with their coordinate expressions near the point.
2. The [top-power comparison](../Kahler/TopPowerComparison.lean) cancels the common factor $2^n n!$ in an interleaved real frame. The proof also covers singular positive semidefinite matrices. [Real-linear pullback](../Kahler/ExteriorPullback.lean) permits different model norms.
3. The [local equivalence](../Kahler/MongeAmpere/LogVolumeChart.lean) treats positivity and volume simultaneously. The [global chart change](../Kahler/MongeAmpere/PositiveSlopeVolume.lean) allows testing in one chart at each point. Both the background and perturbed determinants acquire the same squared absolute Jacobian, so the equation holds in every chart.
4. The [real atlas](../Kahler/MongeAmpere/RealVolumeFrame.lean) and [compatible metric](../Kahler/ModelMetric.lean) supply the Euclidean model, complex structure, positive two-form, smooth tangent metric and length distance. This construction applies separately to the auxiliary background and both signed backgrounds, preserving $F$ and $s$.

### Check the interface

```sh
sh scripts/check-ma.sh
```

The [script](../scripts/check-ma.sh) reads 20 upstream modules and the definition of `LogVolume` at a pinned commit in an isolated directory. It adapts the argument `parallelepiped ℝ b` for mathlib 4.37. The [interface proof](../scripts/compat/RealWedge.lean) establishes `Kahler.Compat.yauEquation_of_solver` assuming the corresponding global solver theorem. The [applications in both dimension ranges](../scripts/compat/Flow.lean) specialize the solver to each background and recover the original global existence and convergence conclusions. Set `MAKH_GIT` to a local Git repository containing the pinned commit for offline access to the upstream sources. This check leaves the upstream solver proof uncompiled.

### Check the solver proof

The [isolated build](../scripts/solver/README.md) uses a single complete revision of TauCeti. It selects the pinned solver sources and 201 local geometry modules, replacing the definition excerpt with `DiniEndpoint.ABAUXSolve`. The [final application](../scripts/solver/ApplySolver.lean) invokes `MAKH.AB.Auxiliary.solve` to prove `Kahler.Compat.yauEquation` for forms on any `ComplexCover (Fin n) κ M`. The geometric hypotheses are quantified inside `G.YauEquation`. The axiom check allows only `propext`, `Classical.choice` and `Quot.sound` for the solver and the resulting theorem.

The [default build](Main.lean) keeps this geometric theorem as an explicit premise. The entry points `manifold_curve_of_volume` and `manifold_higher_of_volume` also accept the equation in real exterior forms. The linked Calabi–Yau and MAKH revisions use Lean 4.34.1 and 4.36.0, respectively. The default build uses 4.37.1. MAKH and the extension library bundle TauCeti modules with overlapping names, so the two source trees must remain in separate Lake dependency graphs.
