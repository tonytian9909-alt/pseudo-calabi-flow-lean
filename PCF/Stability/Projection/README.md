# 到 cscK 轨道的最近点投影

给定紧连通正复维 Kähler 流形上的光滑 cscK 背景 $\omega$。在 Aubin–Mabuchi 能量为零的光滑势切片 $\mathcal H_0$ 中，令 $\mathcal E_0$ 为背景度量在 $\mathrm{Aut}_0(X)$ 下的归一化拉回轨道。[投影入口](../../Projection.lean)实现 [Chen–Zheng §7.2](https://arxiv.org/pdf/1004.2663v3#page=33) 的构造。投影的目标是 $\mathcal E_0$，距离是移动概率体积下的 Mabuchi $d_2$。properness 则使用 $d_1$。

$$
\Pi u=\underset{\rho\in\mathcal E_0}{\operatorname{argmin}}\ d_2(u,\rho).
$$

## 构造与连续性

1. [存在性](ManifoldOrbit.lean)只要比较 $d_2(u,\rho)\le d_2(u,0)$ 的点。它们满足 $d_1(0,\rho)\le 2d_2(0,u)$。用[静止解紧性](CriticalCompact.lean)和同类 cscK 唯一性构造有界轨道的紧覆盖。存在性无需测地线外引。
2. [唯一性](ManifoldOrbitUnique.lean)用轨道测地线及中点比较推出 $d_2(u,\Pi u)^2+d_2(\Pi u,y)^2\le d_2(u,y)^2$，其中 $y$ 是任意轨道点。最近势唯一，提升可以随稳定子改变。
3. [最近点的变化](../../../Kahler/PathDistance/NearestVariation.lean)独立于流。令 $e=d_2(u,v)$、$a=d_2(u,\Pi u)$，则 $|a-d_2(v,\Pi v)|\le e$ 且 $d_2(\Pi u,\Pi v)^2\le4e(a+e)$。结合有界轨道紧性，[投影](../../../Kahler/PathDistance/OrbitRetraction.lean)将 $d_2$ 收敛送到一致收敛，固定点集恰是 $\mathcal E_0$。这也给出 $\Pi^2=\Pi$。

## 在同一提升下重心化

选 $\sigma^*\omega=\omega_{\Pi u}$ 并令 $w=(u-\Pi u)\circ\sigma^{-1}$。[拉回等距](../../../Kahler/PathDistance/MabuchiIsometry.lean)和[轨道上竞争点的搬运](../../../Kahler/PathDistance/OrbitRecenter.lean)给出 $\Pi w=0$ 与 $d_2(w,0)=d_2(u,\Pi u)$。[相对能量](../../../Kahler/PathDistance/ProjectionLift.lean)同时给出 $E(w)=0$，再用 cscK 极小性得到 $\mathcal K(w)=\mathcal K(u)$。

| 原文 | Lean 声明 | 量词和用途 |
| --- | --- | --- |
| §7.2 | `manifoldProjection`、`manifold_projection_retraction` | 在整个光滑切片上构造连续投影 |
| 引理 7.4–7.5 | `manifold_projection_bounds` | 先给半径和阶数，再选势与群元界，最后给目标和指数。取 $k=3$ 得原文的阶数 |
| 引理 7.6 | `manifold_recenter` | 任意提升均保持 K 能量，不要求最近性 |
| 引理 7.7 | `manifold_projection_window` | 固定密度界、正等待时间、阶数和容差后，选取统一的低能量阈值。对后半窗目标和同一个提升，得到全部 $0\le\alpha\le1$ 的 $C^{k,\alpha}$ 界。重启用 $k=2$ |

## 额外的文献前提

[测地线输入](../../../Kahler/PathDistance/MabuchiReferences.lean)仅用于构造唯一投影。[主定理](../../Main.lean)独立使用固定坐标的稳定性。下列各项都没有把投影本身作为假设。

- [Mabuchi](https://ir.library.osaka-u.ac.jp/repo/ouka/all/7518/ojm24_02_01.pdf) 给出同一轨道上的水平测地线。
- [Chen](https://arxiv.org/abs/math/0007057) 给出光滑测地线的长度极小性。
- [Darvas–Lu](https://arxiv.org/abs/1810.04661) 给出 $p=2$ 的距离线段比较。

`import PCF.Projection` 即可使用。运行 `sh scripts/check-main.sh` 同时检查两个独立入口。[投影审计](../../../scripts/CheckProjection.lean)检查具体证明依赖、隔离性和公理。
