# Nearest-point projection onto the cscK orbit

Let $\omega$ be a smooth cscK metric on a compact connected Kähler manifold of positive complex dimension. Write $\mathcal H_0$ for the slice of smooth potentials with zero Aubin–Mabuchi energy. The normalized pullbacks of $\omega$ by $\mathrm{Aut}_0(X)$ form an orbit $\mathcal E_0\subset\mathcal H_0$. The [projection theorem](../../Projection.lean) formalizes the construction in [Chen–Zheng, §7.2](https://arxiv.org/pdf/1004.2663v3#page=33). Projection uses the Mabuchi distance $d_2$ with moving probability volume. Properness uses $d_1$.

$$
\Pi u=\underset{\rho\in\mathcal E_0}{\operatorname{argmin}}\ d_2(u,\rho).
$$

For fixed coefficient matrices and potentials, the [volume convention of Chen–Zheng](../../../Kahler/PathDistance/MabuchiVolumeUnit.lean) multiplies the top power by $2^{-n}$. With $V$ the unscaled mass, the paper's distance is $\sqrt{2^{-n}V}\,d_2$. This [positive common factor](../../../Kahler/PathDistance/MabuchiNearest.lean) preserves all nearest-point comparisons. The normalized energy slice also stays the same.

## Existence, uniqueness and continuity

1. [Existence](ManifoldOrbit.lean) only requires competitors with $d_2(u,\rho)\le d_2(u,0)$. They satisfy $d_1(0,\rho)\le 2d_2(0,u)$. [Compactness of stationary solutions](CriticalCompact.lean) and uniqueness of cscK metrics modulo automorphisms give a compact cover of bounded orbit balls. This step requires no geodesic comparison.
2. [Uniqueness](ManifoldOrbitUnique.lean) follows from orbit geodesics and a midpoint inequality. For every $y\in\mathcal E_0$ the proof gives $d_2(u,\Pi u)^2+d_2(\Pi u,y)^2\le d_2(u,y)^2$. The nearest potential is unique. Lifts can differ by an element of the stabilizer.
3. [Variation of the nearest point](../../../Kahler/PathDistance/NearestVariation.lean) is independent of the flow. For $e=d_2(u,v)$ and $a=d_2(u,\Pi u)$, one has $|a-d_2(v,\Pi v)|\le e$ and $d_2(\Pi u,\Pi v)^2\le 4e(a+e)$. Compactness of bounded orbit balls then shows that [the projection](../../../Kahler/PathDistance/OrbitRetraction.lean) sends $d_2$ convergence to uniform convergence. Its fixed points form exactly $\mathcal E_0$, and $\Pi^2=\Pi$.

## Recentering with one lift

Choose $\sigma$ with $\sigma^*\omega=\omega_{\Pi u}$ and set $w=(u-\Pi u)\circ\sigma^{-1}$. The [pullback isometry](../../../Kahler/PathDistance/MabuchiIsometry.lean) and [transport of orbit competitors](../../../Kahler/PathDistance/OrbitRecenter.lean) give $\Pi w=0$ and $d_2(w,0)=d_2(u,\Pi u)$. The [relative energy identity](../../../Kahler/PathDistance/ProjectionLift.lean) gives $E(w)=0$. Minimality of cscK metrics then gives $\mathcal K(w)=\mathcal K(u)$.

| Chen–Zheng | Lean declaration | Scope and parameter order |
| --- | --- | --- |
| [§7.2](https://arxiv.org/pdf/1004.2663v3#page=33) | `manifoldProjection`, `manifold_projection_retraction` | A continuous projection on the entire smooth energy slice. |
| [Lemmas 7.4–7.5](https://arxiv.org/pdf/1004.2663v3#page=34) | `manifold_projection_bounds` | For fixed $R,k$, choose $C,L$ before $u,\varepsilon,\alpha$. If $\lVert u\rVert_\infty\le\varepsilon\le R$, then $d_2(0,\Pi u)\le\varepsilon$, the local $C^{k,\alpha}$ bound is $C\varepsilon$ and the group distance is at most $L$. Taking $k=3$ recovers the order in the paper. |
| [Lemma 7.6](https://arxiv.org/pdf/1004.2663v3#page=34) | [`manifold_recenter`](ManifoldRecenter.lean) | Every lift of a normalized orbit point preserves K-energy under recentering. No nearest-point hypothesis is needed. |
| [Lemma 7.7](https://arxiv.org/pdf/1004.2663v3#page=35) | `manifold_projection_window` | Fix the log density bound, positive waiting time, derivative order and tolerance. One threshold works for all projections and times in the second half of the window at which the energy is below that threshold. At a chosen time, the same lift gives all $C^{k,\alpha}$ bounds for $0\le\alpha\le1$. Take $k=2$ for restarting. |

## Additional literature hypotheses

[Three geodesic hypotheses](../../../Kahler/PathDistance/MabuchiReferences.lean) enter the proof of uniqueness. The [main flow theorem](../../Main.lean) uses stability in fixed coordinates, independently of this projection. None of the three hypotheses presupposes a projection.

- [Mabuchi](https://ir.library.osaka-u.ac.jp/repo/ouka/all/7518/ojm24_02_01.pdf#page=21) supplies horizontal geodesics within one orbit.
- [Chen](https://arxiv.org/pdf/math/0007057#page=19) supplies length minimality for smooth geodesics.
- [Darvas–Lu](https://arxiv.org/pdf/1810.04661v4#page=3) supplies the distance comparison along metric segments at $p=2$.

The [literature review](../../LimitInputs.md) explains the normalization and use of each result. Import `PCF.Projection` to access the theorems. Run `sh scripts/check-main.sh` from the repository root to check both the main and projection branches. The [projection audit](../../../scripts/CheckProjection.lean) checks proof dependencies, separation of the two branches and allowed axioms.
