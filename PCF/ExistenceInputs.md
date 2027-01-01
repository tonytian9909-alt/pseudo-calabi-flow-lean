# Literature inputs for long-time existence

The [curve theorem](Flow/CurveTheorems.lean) uses items 1–3. The
[higher-dimensional theorem](Main.lean#L31) uses all nine. Here $n>0$
is the complex dimension and $m=2n$ is the real dimension. The counts
refer to results, so two Hölder exponents or several fixed backgrounds
can give several arguments to the same theorem.

This review compares the mathematical statements with the predicates in
[GlobalReferences](Flow/BackgroundProblem.lean#L32). Lean checks the
[split by dimension](Flow/ReferencesByDimension.lean) and the deductions
from those predicates. The cited statements remain hypotheses of the
default build. Item 3 also has a separate Lean implementation. The three
[additional comparisons for convergence](Flow/BackgroundProblem.lean#L42)
and properness enter only after the global solution has been constructed.

## 1. Heat evolution from square-integrable data

[Grigor'yan, Theorem 4.6 and (4.4)](https://www.math.uni-bielefeld.de/~grigor/anman1.pdf#page=105)
gives a smooth heat solution for positive times with convergence to the
initial data in $L^2$ as $t\downarrow0$.
[RiemannianHeat](../Kahler/Heat/RiemannianHeat.lean#L64) restricts this to
continuous $L^2$ data on a smooth connected closed manifold. It uses the
completion of the unnormalized Riemannian volume. Setting the value at
zero and passing to mean-square error for probability volume are
[local deductions](../Kahler/Heat/RiemannianHeat.lean#L131).

The real generator is $\operatorname{div}\nabla$. The
[factor of two](../Kahler/LaplaceBeltrami.lean#L42) relative to the
complex Laplacian is proved in Lean. On curves only the background
metric is needed. In higher dimension [LCMA](../LCMA/Spatial.lean)
uses the result separately for each eligible metric on the refined atlas.
No bound uniform in those metrics is required.

## 2. Whole-space Schauder estimate

[Lunardi, Theorem 5.1.4(iv), (5.1.20), pp. 184–185](https://link.springer.com/book/9783034805568)
applies on $[0,1]\times\mathbb R^m$ with zero initial data and zero
lower-order coefficients. The matrix in
[MatrixUniform](../Kahler/Parabolic/ParabolicSchauderReference.lean#L29)
is symmetric, uniformly elliptic, independent of time and bounded in
$C^\beta$. The forcing is jointly uniformly continuous, with finite
$\sup_t\|f(t,\cdot)\|_{C^\beta}$. No time Hölder exponent is needed.

The zero datum lies in $C^{2+\beta}$, so the estimate reaches $t=0$.
[Lunardi](../Kahler/Parabolic/ParabolicSchauderReference.lean#L46)
retains a [bounded classical solution](../Kahler/BoundedClassical.lean)
and the sum of the spatial Hölder norms of its ordered second derivatives.
The constant is chosen **after** the matrix and **before** the forcing.
It can absorb finite-dimensional norm factors.
[Uniqueness](../Kahler/Parabolic/ParabolicSchauderReference.lean#L80)
transfers the bound to the localized solution. The smooth theorem uses
$\beta=1/4$ and on curves also $1-2/4=1/2$.

## 3. Positive-slope complex Monge–Ampère equation

[Yau, §6, Lemma 2, p. 378](https://doi.org/10.1002/cpa.3160310304)
gives, on a compact Kähler manifold, for every smooth real $F$ and
$k>0$, a smooth $\psi$ with $(g_{i\bar j}+\psi_{i\bar j})>0$ and

$$
\det(g_{i\bar j}+\psi_{i\bar j})
  = e^{k\psi+F}\det(g_{i\bar j}).
$$

[YauEquation](../Kahler/MongeAmpere/PositiveSlopeEquation.lean#L27)
retains existence alone. The positive slope fixes the additive constant.
There is no separate mass constraint on $e^F$ or uniform bound as $k$
tends to zero. The [two signed backgrounds](../Kahler/Pluripotential/EnvelopeReferences.lean#L29)
have [forms](../Kahler/Pluripotential/ContactForm.lean#L23)
$A\omega\pm\mathrm{Ric}(\omega)$ fixed before choosing an obstacle.
Higher dimension also requires
the auxiliary equation on the original background in the refined atlas.
The [volume formulation](../Kahler/MongeAmpere/PositiveSlopeVolume.lean)
is equivalent. The [separate solver](../scripts/solver/README.md)
[targets this predicate](../scripts/solver/ApplySolver.lean) in its own
dependency environment.

## 4. Relative volume and two-point oscillation

[Hassannezhad–Kokarev–Polterovich, proof of Proposition 2.2 and (2.4), pp. 820–821](https://ems.press/content/serial-article-files/33588#page=14)
supply the two parts of [BallReference](../Kahler/RiemannianBalls.lean#L35).
For $\mathrm{Ric}\ge -(m-1)c\,g$, $c>0$, put $E=e^{(m-1)R\sqrt c}$.
Equation (2.4) gives $V(B_R)\le E(R/r)^m V(B_r)$ for $0<r<R$.
The second estimate comes from the **proof** before averaging. Set
$p=1$, take the whole manifold as the domain and both endpoint sets
equal to $B_R$. For smooth $f$ the resulting estimate is

$$
\int_{B_R}\int_{B_R}|f(x)-f(y)|\,dV(y)\,dV(x)
\le 2^{m+1} E R V(B_R)\int_{B_{2R}} |df|\,dV.
$$

For a minimizing segment of length $s\le 2R$, the half with
$s/2\le t\le s$ has $s/t\le2$ and $s-t\le R$. Thus the model radial
Jacobian ratio is at most $2^{m-1}E$. Integrating over a length at most
$2R$ and counting both halves gives the displayed coefficient. The
nearer endpoint places each segment point in $B_{2R}$. The
[curvature conversion](../Kahler/RiemannianBalls.lean#L58) uses
$c=K/(m-1)$ when the lower bound is $-K$ with $K>0$.

## 5. Parabolic Harnack inequality

[Li–Yau, Theorem 2.3, pp. 168–169](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6384-11511_2006_Article_BF02399203.pdf#page=17)
applies to positive solutions of the real heat equation on the compact
manifold. Convexity and the Neumann condition are vacuous for empty
boundary. With $\mathrm{Ric}\ge-Kg$, $K\ge0$, $\alpha=2$ and
$h=t_2-t_1>0$ for $t_1>0$, the
[factor](../Kahler/RealHarnack.lean#L22) multiplying $u(y,t_2)$ is

$$
(t_2/t_1)^m \exp\left(\sqrt2\,mKh+\frac{d(x,y)^2}{2h}\right).
$$

[LiYauReferenceAt](../Kahler/Heat/RiemannianHarnack.lean#L30) takes
the generator, distance and Ricci bound for the same metric. Each
metric may have its own $K$.

## 6. Weighted solution of the $\bar\partial$ equation

[Demailly, Corollary (5.3), p. 33](https://www-fourier.univ-grenoble-alpes.fr/~demailly/manuscripts/trieste.pdf#page=33)
applies on a [domain with a smooth plurisubharmonic exhaustion](../Kahler/DomainPSH.lean#L21).
In [DemaillyC2](../Kahler/Dbar/WeightedDbarVolume.lean#L74) the Kähler
form is $\omega=i\partial\bar\partial P>0$ and the trivial line bundle
has weight $\varphi\in C^2$. Positivity of the Levi current of
$2\varphi-\delta P$ gives curvature at least $\delta\omega$, $\delta>0$.

The data form an $(n,1)$-form with locally integrable coefficients,
distributionally closed and of finite weighted energy. The solution has
degree $(n,0)$ since $\bar\partial$ preserves holomorphic degree.
Taking $q=1$ gives the exact multiplier $1/\delta$ for the squared
norms, both with weight $e^{-2\varphi}$ and volume $\omega^n/n!$.
The [frame convention](../Kahler/UnitaryFormEnergy.lean#L28) places the
antiholomorphic slot first. Writing $\Psi=2\varphi$ preserves $\delta$.
The separate [point extension estimate](../Kahler/Dbar/ChartPointExtension.lean)
already follows from the imported hyperplane extension theorem in Lean.

## 7. Interior mean value on a cylinder

[Li–Schoen, Theorem 1.1, p. 282](https://projecteuclid.org/journals/acta-mathematica/volume-153/issue-none/Lp-and-mean-value-properties-of-subharmonic-functions-on-Riemannian/10.1007/BF02392380.pdf#page=4)
sets the geometric conditions for
[Theorem 2.1, p. 287](https://projecteuclid.org/journals/acta-mathematica/volume-153/issue-none/Lp-and-mean-value-properties-of-subharmonic-functions-on-Riemannian/10.1007/BF02392380.pdf#page=9).
[LiSchoen](../Kahler/Heat/CylinderMean.lean#L42) uses a smooth compact
connected cylinder of dimension $d=m+1$ with nonempty boundary,
$\mathrm{Ric}\ge -(d-1)H g$ and center at distance at least five from
both faces. The interior has Riemannian volume and the boundary has
zero mass. Taking $p=R=1$ and $\tau=1/4$ gives, for nonnegative
$C^2$ functions with $\Delta W\ge0$ in the unit ball,

$$
\sup_{B_{3/4}}W\le 4^{A(1+\sqrt H)}V(B_1)^{-1}\int_{B_1}W\,dV .
$$

The dimension alone fixes $A$ before the metric, scale, $H$, interval
or test function. The [center estimate](../Kahler/Heat/CylinderMean.lean#L74)
uses half-width six to ensure the required clearance.

## 8. Sobolev gain under an entropy bound

[Guo–Song–Sturm, Theorem 1.1, (1.1), pp. 1–2](https://arxiv.org/pdf/2612.34995v1#page=2)
uses $\int_X\omega_X^n=1$ and
$d\mu=\omega^n/\int_X\omega^n=\rho\,\omega_X^n$.
[NashSobolevAt](../Kahler/Sobolev/EntropySobolevReference.lean#L42)
fixes $K>0$ before the constant, then allows all moving Kähler metrics
with $\int|\log\rho|^s\,d\mu\le K$. The test functions are $C^1$
Sobolev functions centered by their $\mu$-mean. The factor
$I_\omega=\int_X\omega\wedge\omega_X^{n-1}$ stays explicit. Section 2
of the paper fixes the same complex gradient convention
$|\nabla f|^2_\omega=\operatorname{tr}_\omega(i\partial f\wedge\bar\partial f)$.
The constant depends only on $X,\omega_X,n,s,K,\chi$. No common density
lower bound is used.

The [chosen gain](../Kahler/Sobolev/EntropySobolevGain.lean) for
$s=2n$ is $\chi=1+1/(2n)$. The gap to the strict upper threshold
$ns/(ns-s+n)=2n/(2n-1)$ is $1/(2n(2n-1))>0$.

## 9. Third derivatives from the log density

[Chen–He, (4.2) and the preceding local estimate, p. 14](https://arxiv.org/pdf/1004.0543v2#page=14)
give the bound used by [ChenHeReference](../Kahler/MongeAmpere/W3Reference.lean#L45).
Here $q=4n>2n$ and the background is fixed. For each $K>0$ one must
choose $L$ **before** any smooth log density $F$ or time slice.
The interface requires $\|F\|_{W^{1,q}}\le K$, mass compatibility
$\int e^F dV_g=V_g(X)$ and an existing smooth positive solution
normalized by $\int\phi\,dV_g=0$.

Use the constant approximation sequence $F_j=F$. It retains the
required mass and satisfies the source's $K+1$ bound. On a fixed finite
cover the [covariant norm](../Kahler/MongeAmpere/W3Norm.lean) takes one
$q$-th root after summing moments. The comparison with a sum of norms
costs at most $(j+1)^{1-1/q}$ at order $j$. Estimate (4.2)
gives one normalized solution of $W^{3,q}$ norm at most $L$.
[Uniqueness](../Kahler/MongeAmpere/W3Density.lean#L27) identifies it
with the normalized slice. The [change of gauge](../Kahler/MongeAmpere/W3MeanGauge.lean)
is proved separately. This use leaves general weak solvability outside
the argument.
