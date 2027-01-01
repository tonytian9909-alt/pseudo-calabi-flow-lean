# 基础库、复用范围与外部前提

[主定理](Main.lean)按证明步骤组织。本页记录哪些结论由 Lean 库直接提供，以及比对公开项目后仍需保留的[文献前提](Release.md)。检索范围包括 GitHub、[Mathlib 文档](https://leanprover-community.github.io/mathlib4_docs/)、[Lean 社区讨论归档](https://leanprover-community.github.io/archive/)和 [Reservoir](https://reservoir.lean-lang.org/)。以下比对限于所列源码版本。

## 构建与复核

[Lake 配置](../lakefile.toml)和[锁文件](../lake-manifest.json)指定了两个直接依赖。

| 依赖 | 本仓库使用的版本 | 用途 |
| --- | --- | --- |
| [mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) | Lean 与 mathlib 均为 4.37.1 | 微分几何、微积分、分布、测度、矩阵与函数分析 |
| [l2-extension-lean](https://github.com/callitanything/l2-extension-lean/tree/47deb42832d3d83cd31797814ad262438bfa878f) | `47deb42832d3d83cd31797814ad262438bfa878f` | Ohsawa–Takegoshi 延拓、PSH 判据及其随附的 TauCeti 和 PaperLib 模块 |

上游延拓库原用 Lean 4.37.0。本仓库在同一个 4.37.1 环境中从源码构建所用模块。请保留锁文件，避免把上游[随附的两个库](https://github.com/callitanything/l2-extension-lean/blob/47deb42832d3d83cd31797814ad262438bfa878f/vendor/README.md)以不同版本重复引入。

```sh
lake exe cache get
sh scripts/check-main.sh
```

[独立导入测试](../scripts/CheckLCMA.lean)只导入 LCMA。[主线审计](../scripts/MainAudit.lean)从存在性证明追踪到上游延拓定理，检查公开定理的前提顺序，并逐个核对本地声明所依赖的公理。局部替换另有证明项检查，覆盖 Levi 形式、Hessian 极值判据、正定矩阵分解和 Beta 积分。

## 从超平面延拓到 LCMA

给定复维 $n$、欧氏直径上界 $D>0$ 及坐标中欧氏体积的 $a$ 倍 $d\nu=a\,dV$。对有光滑多重次调和耗尽函数的域 $U$、连续多重次调和权 $\Phi$ 和 $q\in U$，存在全纯函数 $g$ 满足 $g(q)=1$ 且

$$
\int_U |g|^2 e^{-\Phi}\,d\nu
\le aD^{2n}(16\pi)^n e^{-\Phi(q)}.
$$

这里 $dV$ 取复欧氏空间的实 Lebesgue 测度在函数坐标下的推前。上界中的系数在选取 $U,\Phi,q$ 之前确定。任意固定的加法 Haar 测度可以用正倍数换算。

1. [PSH 判据](../Kahler/Pluripotential/ExtensionPSH.lean)在复直线上解圆盘 Dirichlet 问题，把调和比较转成上游采用的圆周次均值不等式。耗尽函数沿用同一组紧次水平集。
2. [零维截面](../Kahler/Dbar/ExtensionSlice.lean)调用上游[单位直径超平面延拓](https://github.com/callitanything/l2-extension-lean/blob/47deb42832d3d83cd31797814ad262438bfa878f/KahlerExtension/OhsawaTakegoshi/NormalSolver.lean#L625)及[逐次延拓](https://github.com/callitanything/l2-extension-lean/blob/47deb42832d3d83cd31797814ad262438bfa878f/KahlerExtension/OhsawaTakegoshi/Flag.lean#L58)。在零维截面取常数 1，截面体积为 1。每增加一个复维用一次[常数 $16\pi$](https://github.com/callitanything/l2-extension-lean/blob/47deb42832d3d83cd31797814ad262438bfa878f/KahlerExtension/OhsawaTakegoshi/FrameConcentration.lean#L29)。
3. [坐标及体积转换](../Kahler/Dbar/ChartPointExtension.lean)用同一个复线性同构搬运域、权、全纯函数与积分。[伸缩](../Kahler/Dbar/WeightedPointExtension.lean)贡献实维数次幂 $D^{2n}$。可单独检查精确常数。
4. [LCMA 的局部估计](../LCMA/Spatial.lean)直接应用 `Kahler.ComplexCover.pointL2`。使用高维主定理时，原先紧随 `LiYauReference` 的 `DemaillyPoint` 参数已删除。`DemaillyPointAt` 所带的对数极点分母属于更强的可选条件。本证明只用上式，带矩阵权的 $\bar\partial$ 估计仍单列。

```lean
import Kahler.Dbar.ChartPointExtension

#check Kahler.pointExtension_scaled
#check Kahler.ComplexCover.pointL2
#print axioms Kahler.ComplexCover.pointL2
```

## 共享几何与分析

| 复用内容 | 本地接口及约定 |
| --- | --- |
| [TauCeti 的 Levi 形式](https://github.com/callitanything/l2-extension-lean/blob/47deb42832d3d83cd31797814ad262438bfa878f/vendor/TauCeti/Analysis/Complex/LeviForm/Basic.lean#L129) | [矩阵配对](../Kahler/UpperClassical.lean)把 $v^T H\bar w$ 写为 $L(w,v)$，第一变量共轭线性。[实度量](../Kahler/ComplexHessianForm.lean)取 $2\operatorname{Re}L(w,v)$。两个复导数各带 $1/2$。[图册 Laplacian](../Kahler/ChartLaplacian.lean)复用[同一实二阶导数映射](../Kahler/ComplexHessianMap.lean)。 |
| [实 Hessian 极值判据](https://github.com/callitanything/l2-extension-lean/blob/47deb42832d3d83cd31797814ad262438bfa878f/vendor/TauCeti/Analysis/Calculus/DerivativeTest.lean#L133) | [局部最小值](../Kahler/LocalMinimum.lean)用邻域可微性得到任意方向二阶导非负，[抛物型罚函数](../Kahler/EuclideanMaximum.lean)沿用同一判据。 |
| [Levi-Civita 联络](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/LeviCivita.html) | [Hessian 的迹](../Kahler/HessianTrace.lean)、[Koszul 公式](../Kahler/ChartKoszul.lean)和 [Ricci 张量](../Kahler/IntrinsicRicci.lean)使用 mathlib 的度量联络和无挠性。 |
| 积分与弱导数 | [图册测度](../Kahler/ChartMeasure.lean)用 Jacobian 换元，[分部积分](../Kahler/IntegrationByParts.lean)用方向导数公式，[弱方程](../Kahler/Dbar/DbarDistribution.lean)使用 mathlib 的分布导数。 |
| PDE 和函数分析 | [Bochner 计算](../Kahler/Bochner.lean)使用正交基下的 Laplacian。[磨光](../Kahler/Mollify.lean)用紧支撑卷积微分和逼近估计。[移位算子](../Kahler/ShiftedFredholm.lean)用紧算子的 Fredholm 择一定理。 |
| 正定矩阵与积分 | [正规标架](../Kahler/SimultaneousFrame.lean)使用严格正元的可逆 Gram 分解。[Bernstein 积分](../Kahler/BernsteinIntegral.lean)使用 Beta 与 Gamma 函数恒等式。 |

## 仍需外部结果的接口

使用下面的表时需同时核对定义、函数空间、参数量词和体积约定。候选项目并未加入 Lake 依赖。检索没有找到匹配证明的条目，后续可按左栏的 Lean 类型继续核查。

| 主线需要的结果 | 已核对的候选与差距 |
| --- | --- |
| [正斜率 Monge–Ampère 可解性](../Kahler/MongeAmpere/PositiveSlopeEquation.lean) | [Calabi–Yau](https://github.com/wxkj99/calabi-yau/blob/91b1ddf000c7028bc42ae6102eba0e2042eb37ff/Comparator/Challenge.lean#L49-L55)处理归一化的给定密度 $e^F$。这里要求对任意光滑 $F$ 和每个 $k>0$ 解出含未知量的 $e^{F+k\psi}$。[MAKH 的 solve](https://github.com/YijieMiao/AlmostHermitianMA-Lean/blob/fcbe2e3cb1556454cc6346fcf4466dfc6b2ba100/DiniEndpoint/ABAUXSolve.lean#L101-L111)覆盖正斜率。在[单独的求解器构建](../scripts/solver/README.md)中已由该定理证明本项目的 `YauEquation`。 |
| [热解存在](../Kahler/Heat/RiemannianHeat.lean)和 [Harnack](../Kahler/Heat/RiemannianHarnack.lean) | [热半群](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Analysis/Heat/Smoothing/Scalar/HeatFlow.lean#L2431)须对齐本项目的完备化体积、实 Laplacian、正时间光滑性与 $L^2$ 初迹。[非负 Ricci 的 Harnack](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Analysis/Parabolic/Harnack/LiYauHarnack.lean#L448)只处理 $K=0$，本项目允许 $\mathrm{Ric}\ge -K g$。 |
| [球估计](../Kahler/RiemannianBalls.lean)和[柱体均值](../Kahler/Heat/CylinderMean.lean) | [Bishop–Gromov 比较](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Comparison/Volume/BishopGromovNonpositiveLocal.lean#L634-L649)可用于体积比。还需指定的指数常数、双倍球上的局部 $L^1$ Poincaré 不等式及乘积柱上的 Li–Schoen 估计。 |
| [零初值抛物方程](../Kahler/Parabolic/ParabolicSchauderReference.lean) | [经典 Schauder 估计](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Analysis/Parabolic/Euclidean/Nondivergence/ClassicalSchauder.lean#L546)针对已有的解。本项目还要求存在性，右端假设为时空一致连续并具有统一的空间 Hölder 界。 |
| [带权 $\bar\partial$](../Kahler/Dbar/WeightedDbarVolume.lean) | [欧氏标量权定理](https://github.com/callitanything/l2-extension-lean/blob/47deb42832d3d83cd31797814ad262438bfa878f/vendor/PaperLib/Analysis/SeveralComplexVariablesDbar/PseudoconvexHormander.lean#L325-L338)用 $c(z)I$ 和 $\lvert G\rvert^2/c(z)$。这里需在曲率下界 $\delta A(z)$ 下保留 $A(z)^{-1}$ 对应的对偶范数和 $1/\delta$。 |
| [熵 Sobolev](../Kahler/Sobolev/EntropySobolevReference.lean)与 [$W^{3,q}$](../Kahler/MongeAmpere/W3Reference.lean) | [固定度量的紧流形 Sobolev 不等式](https://github.com/wxkj99/calabi-yau/blob/91b1ddf000c7028bc42ae6102eba0e2042eb37ff/CalabiYau/Geometry/Kahler/Sobolev/Compact.lean#L24)未给出熵控制下的变度量统一常数。还需要固定 $q=4n$，先给背景和 $W^{1,q}$ 上界，再为所有符合条件的解统一选常数。 |
| [势空间路径下界](../Kahler/PathDistance/D1PathBound.lean)、[极小性](../Kahler/Energy/CscKMinimum.lean)和[模群唯一性](../Kahler/Energy/CscKUniqueness.lean) | [WeightedYTD 的距离](https://github.com/david44hello/paper_weighted_extremal_metrics_kahler_classes/blob/f259b0441c536e25c9094a833411fb4eb9f3e744/lean/WeightedYTD/Defs/Metric.lean#L211-L237)针对环面不变势。这里需要一般光滑路径的统一长度下界及 cscK 度量的两个静态结论。三项仅用于收敛。 |

## 正斜率方程的兼容性检查

令 $s>0$。对任意光滑实函数 $F$，要求解的方程为

$$
(\omega+i\partial\bar\partial v)^n=e^{F+s v}\omega^n,\qquad
\omega+i\partial\bar\partial v>0.
$$

- [投影 Hessian](../Kahler/ProjectedHessian.lean)把 $-dv\circ J$ 的外微分、$(1,1)$ 投影和系数 $1/2$ 对齐。只需复结构和势在该点附近一致。
- [顶次幂](../Kahler/TopPowerComparison.lean)在交错的实基上消去共同的 $2^n n!$。证明也适用于奇异半正定矩阵。[实线性拉回](../Kahler/ExteriorPullback.lean)允许改变模型范数。
- [局部等价](../Kahler/MongeAmpere/LogVolumeChart.lean)同时处理正性和体积。通过[全局换图](../Kahler/MongeAmpere/PositiveSlopeVolume.lean)，每点选一张图测试即可得到所有图上的方程。背景和扰动矩阵的行列式都乘上同一个雅可比模平方。
- [实图册](../Kahler/MongeAmpere/RealVolumeFrame.lean)及[相容度量](../Kahler/ModelMetric.lean)构造欧氏模型、复结构、正二形式、光滑切丛度量与长度距离。对辅助背景和两个带符号背景分别构造，常数项和斜率均保持原值。

```sh
sh scripts/check-ma.sh
```

[脚本](../scripts/check-ma.sh)在独立目录内从固定提交读取 20 个上游模块及 `LogVolume` 的定义。适配 mathlib 4.37 的 `parallelepiped ℝ b` 参数。[接口检查](../scripts/compat/RealWedge.lean)证明 `Kahler.Compat.yauEquation_of_solver`，仅以对应的全局解算定理为前提。[两种维数的应用](../scripts/compat/Flow.lean)将同一解算定理分别用于每个背景，给出原始的全时解和极限结论。可通过 `MAKH_GIT` 指定含该提交的本地 Git 仓库。该命令不编译上游求解器证明。

### 用上游证明消去可解性前提

[完整复核步骤](../scripts/solver/README.md)使用一套完整的 TauCeti。它从固定版本选择求解器及 201 个本项目几何模块，并用实际 `DiniEndpoint.ABAUXSolve` 取代定义摘录。[最终应用](../scripts/solver/ApplySolver.lean)直接调用 `MAKH.AB.Auxiliary.solve`，证明 `Kahler.Compat.yauEquation`。该定理适用于任意 `ComplexCover (Fin n) κ M` 上的形式，求解前提由 `G.YauEquation` 自身的量词指定。上游求解器和换算后的定理均只依赖三项标准公理。

[默认主线](Main.lean)仍显式接收该几何定理，另有 `manifold_curve_of_volume` 和 `manifold_higher_of_volume` 可接收实形式方程。Calabi–Yau 使用 Lean 4.34.1，MAKH 使用 4.36.0，默认构建采用 4.37.1。上游 MAKH 与延拓库随附的 TauCeti 存在同名模块，避免将两套源码直接混入同一 Lake 依赖图。
