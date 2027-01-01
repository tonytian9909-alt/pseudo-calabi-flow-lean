# External results for convergence, projection and contact sets

This review compares seven Lean hypotheses with the cited statements. All seven remain explicit assumptions wherever they are used. Lean checks the deductions from these hypotheses. The comparisons with the papers, including the geometric argument in §4 below, are mathematical checks made outside Lean.

| Application | Additional assumptions reviewed here |
| --- | --- |
| [Convergence of the global flow](Flow/ManifoldTheorems.lean) | [Sections 1–3](Flow/OriginalReferences.lean), packaged in `FormLimitReferences` |
| [Projection onto the cscK orbit](Projection.lean) | [Sections 4–6](../Kahler/PathDistance/MabuchiReferences.lean), packaged in `GeodesicReferences` |
| [Equality on the contact set](C0Estimate/ContactCorollary.lean) | [§7](../Kahler/ContactRestriction.lean), applied for each sign |

All statements concern a compact connected Kähler manifold of complex dimension $n>0$. Write $V=\int_X\omega^n$ and $\omega_f=\omega+i\partial\bar\partial f$. The probability volume at $f$ is $\omega_f^n/V$. A cscK metric has constant scalar curvature.

## Convergence

The [main theorem](Flow/ManifoldTheorems.lean) chooses the global metric and potential before imposing properness. [`ProperModulo`](../Kahler/FormProper.lean) follows [Tian–Zheng, Definition 6.1](https://arxiv.org/pdf/2612.44063v1#page=71). On the zero Aubin–Mabuchi energy slice, the Mabuchi energy is bounded below and tends to infinity along any sequence whose $d_1$ distance from zero modulo the identity component of the automorphism group tends to infinity. The distance takes an infimum over normalized orbit representatives. This assumption prescribes no linear rate of growth.

### 1. Darvas's lower bound for path length

[`Form.DarvasPathBound`](../Kahler/PathDistance/D1PathBound.lean) assumes $V=1$. The constant $C>1$ is chosen before the path and both endpoints. For a smooth admissible path $\varphi$ from $f$ to $g$, the comparison is

$$
\frac{1}{C}\int_X |f-g|\,(\omega_f^n+\omega_g^n)
\le d_1(f,g)\le L_1(\varphi).
$$

Take the normalized Young weight $\chi(t)=|t|$ at $p=1$ in [Darvas, (1)–(2)](https://arxiv.org/pdf/1409.2072v2#page=2). The two endpoint norms in [(7)](https://arxiv.org/pdf/1409.2072v2#page=4) give the integral on the left. [Theorem 4.17](https://arxiv.org/pdf/1409.2072v2#page=22) identifies the metric on smooth potentials inside the completion. The lower estimate in [Theorem 5.5](https://arxiv.org/pdf/1409.2072v2#page=25) gives the first inequality. Restricting a Lean path defined on all real times to $[0,1]$ gives a competitor for the second.

The Lean input compares the two outer quantities. [`DarvasPathBound.comparison`](../Kahler/PathDistance/D1PathBound.lean) takes the infimum over competitors. To [reduce to unit mass](../Kahler/PathDistance/LocalUnitD1.lean), scale the form and both potentials by $V^{-1/n}$. The [scaling identities](../Kahler/PathDistance/D1Scale.lean) preserve probability volume and multiply both sides by the same positive factor.

### 2. A smooth cscK metric minimizes the Mabuchi energy

[`Form.BermanMinimum`](../Kahler/Energy/CscKMinimum.lean) compares two smooth admissible potentials $F,H$ in a single class. If $F$ gives a cscK metric, its Calabi energy vanishes. [Berman–Berndtsson, Corollary 1.2](https://arxiv.org/pdf/1405.0401v3#page=3) yields $\mathcal M(F)\le\mathcal M(H)$.

The sign in [(1.1)–(1.2)](https://arxiv.org/pdf/1405.0401v3#page=1) is average scalar curvature minus scalar curvature. With $d=2\pi$, the authors use $dd^c=i\partial\bar\partial/d$ and the [corresponding Ricci convention](https://arxiv.org/pdf/1405.0401v3#page=11). At $F=2\pi f$ the metric is $\omega_f$. The factor $d$ in the potential velocity cancels the factor $1/d$ in the scalar curvature defect. [`wedgeEnergy`](../Kahler/WedgeEnergy.lean) integrates from a common origin using full volume. The additive constant cancels and [`BermanMinimum.inClass`](../Kahler/Energy/CscKMinimum.lean) divides the inequality by the positive mass $V$. Only the smooth minimum property is needed.

### 3. Uniqueness modulo automorphisms

[`Form.BermanUniqueness`](../Kahler/Energy/CscKUniqueness.lean) takes smooth Kähler forms $U,W$ of constant scalar curvature. Lean asks for primitives of both differences from a fixed background. Subtracting the primitives gives the common cohomology class required by [Berman–Berndtsson, Theorem 1.3](https://arxiv.org/pdf/1405.0401v3#page=4).

The conclusion is $U=\sigma^*W$ for some $\sigma$ in the [identity component of the biholomorphisms](../Kahler/ComplexIdentityComponent.lean), with the compact-open topology. [`PullsCoefficients`](../Kahler/HermitianPull.lean) uses that order. [`BermanUniqueness.inClass`](../Kahler/Energy/CscKUniqueness.lean) exchanges the two inputs to obtain the direction of the action used by the flow. The metric $W$ can have a nontrivial stabilizer, so this statement gives no unique choice of $\sigma$.

## Projection onto the cscK orbit

[Existence of a nearest point](Stability/Projection/ManifoldOrbit.lean) uses compactness. The three [geodesic assumptions](../Kahler/PathDistance/MabuchiReferences.lean) below supply the [orbit midpoint](../Kahler/PathDistance/MabuchiOrbitSegment.lean) and the comparison needed for [uniqueness of the nearest potential](Stability/Projection/ManifoldOrbitUnique.lean). The main flow theorem does not require them.

### 4. Mabuchi geodesics inside a cscK orbit

`MabuchiOrbitGeodesics` combines several results from Mabuchi's *Some symplectic geometry on compact Kähler manifolds, I*. The following steps explain the extra content of the Lean assumption beyond total geodesicity.

1. Start from two pullbacks of the same cscK metric by elements of the identity component. [Remark 5.3.4](https://ir.library.osaka-u.ac.jp/repo/ouka/all/7518/ojm24_02_01.pdf#page=20) places them in the same connected orbit.
2. [Corollary 6.2.1 and Theorem 6.3](https://ir.library.osaka-u.ac.jp/repo/ouka/all/7518/ojm24_02_01.pdf#page=21) identify the component as a finite-dimensional Riemannian symmetric space and give total geodesicity. Such a space is complete. Hopf–Rinow supplies a joining geodesic, which extends to all real times as required by [`SmoothPath`](../Kahler/SmoothKahlerPath.lean).
3. Use the [normalization of potentials](https://ir.library.osaka-u.ac.jp/repo/ouka/all/7518/ojm24_02_01.pdf#page=5) and the [potential geodesic equation](https://ir.library.osaka-u.ac.jp/repo/ouka/all/7518/ojm24_02_01.pdf#page=11) to take the horizontal lift. Its initial energy is zero and its velocity has zero moving mean. [Theorem 3.5](https://ir.library.osaka-u.ac.jp/repo/ouka/all/7518/ojm24_02_01.pdf#page=13) describes the all-time geodesic generated by the group action.

The input specifies the endpoint metrics. [Horizontality](../Kahler/PathDistance/MabuchiHorizontal.lean) keeps the energy zero, which fixes the additive constants of the endpoint potentials. Identical endpoints admit a constant path. This reasoning supplies smooth geodesics only inside the orbit. The complete geometric construction, including the horizontal lift, remains external.

### 5. Minimal length of a smooth geodesic

`ChenGeodesicMinimum` starts with a smooth solution of [Chen's equation (1), §2.3](https://arxiv.org/pdf/math/0007057#page=4). [Corollary 2](https://arxiv.org/pdf/math/0007057#page=14) identifies it with the unique weak geodesic for its boundary values. [Definition 5](https://arxiv.org/pdf/math/0007057#page=17) and [Corollary 3](https://arxiv.org/pdf/math/0007057#page=19) imply that its length is at most the length of every smooth competitor with the same endpoint potentials. For equal endpoints the unique geodesic is constant.

The [acceleration identity](../Kahler/PathDistance/MabuchiAcceleration.lean) matches the half squared real gradient in Chen's equation with the squared complex gradient. The [volume conversion](../Kahler/PathDistance/MabuchiRiemannian.lean) multiplies all probability-normalized lengths by $\sqrt{V/n!}$ to give lengths for $\omega_\varphi^n/n!$. This common factor cancels.

### 6. Squared distance along a segment

`DarvasLuComparison` assumes smooth values and $d_2(\varphi_s,\varphi_t)=|s-t|d_2(\varphi_0,\varphi_1)$ on the interval. It imposes no time differentiability. The estimate in [Darvas–Lu, Theorem 1.1(i)](https://arxiv.org/pdf/1810.04661v4#page=3) is stated for the canonical finite-energy geodesic. [Theorem 1.2](https://arxiv.org/pdf/1810.04661v4#page=3) at $p=2$ gives uniqueness, so the segment in the Lean premise is that geodesic. Substitution of $p=2$ gives

$$
d_2(u,\varphi_t)^2\le (1-t)d_2(u,\varphi_0)^2+t d_2(u,\varphi_1)^2
-t(1-t)d_2(\varphi_0,\varphi_1)^2.
$$

The [ambient distance in §2](https://arxiv.org/pdf/1810.04661v4#page=8) uses probability volume. [`distanceL2_eq_intervalDistanceL2`](../Kahler/PathDistance/MabuchiInterval.lean) connects it to the normalized formulation at the endpoints. At $t=1/2$ the subtracted term is one quarter of the squared endpoint distance. The [projection inequality](../Kahler/PathDistance/OrbitPythagorean.lean) uses this strict improvement when the endpoints differ.

## Contact sets

### 7. Di Nezza–Trapani restriction formula

[`Potential.DiNezzaTrapani`](../Kahler/ContactRestriction.lean) specializes [Di Nezza–Trapani, Theorem 1](https://arxiv.org/pdf/1912.12720v1#page=2) to a Kähler background $\theta$, a continuous $\theta$-plurisubharmonic function $u$ and a $C^2$ obstacle $f\ge u$. For $D=\{u=f\}$ it gives

$$
\mathbf 1_D(\theta+i\partial\bar\partial u)^n
=\mathbf 1_D(\theta+i\partial\bar\partial f)^n.
$$

The Kähler class is pseudoeffective. A convention $dd^c=c\,i\partial\bar\partial$ with $c>0$ gives this same formula by using $u/c,f/c$, which preserve the coincidence set. The [bounded distributional Laplacian](../Kahler/DistributionLaplacian.lean) of $f$ supplies the [regularity required in §2](https://arxiv.org/pdf/1912.12720v1#page=4). On a compact manifold the truncations of continuous $u$ stabilize, so the [non-pluripolar product](../Kahler/Pluripotential/NonPluripolar.lean) agrees with the [continuous wedge product](../Kahler/Pluripotential/ContinuousWedgeProduct.lean). The Lean formula integrates the signed coefficient of the obstacle's full top power in each chart. [`restrict_wedge` and `contactRestriction`](../Kahler/ContactRestriction.lean) assemble the measures and cancel the common volume factor.

The restriction theorem alone says nothing about mass outside $D$. For envelopes, [`contactLaw_of_restriction`](../Kahler/Pluripotential/ContactRestriction.lean) obtains support separately. [`ContactEstimates.contact_eq`](C0Estimate/ContactCorollary.lean) applies this to $\theta_\pm=A\omega_0\pm\operatorname{Ric}(\omega_0)$ and $f_\pm=A\varphi\pm P$ to recover the equality in [Tian–Zheng, (6.20)](https://arxiv.org/pdf/2612.44063v1#page=72). The long-time existence proof needs only [domination](../Kahler/Pluripotential/EnvelopeDomination.lean).
