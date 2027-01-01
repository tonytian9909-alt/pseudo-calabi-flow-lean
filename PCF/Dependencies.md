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
sh scripts/verify.sh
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

[光滑主线](Release.md)列出逐项出处。[分维数等价定理](Flow/ReferencesByDimension.lean)说明哪些接口在各维数实际启用。下表比较上游候选与所用命题。正斜率方程已有独立的 Lean 求解器适配。其余条目中的候选结果尚不能直接替换对应的前提。

| 主线需要的结果 | 已核对的候选与差距 |
| --- | --- |
| [正斜率 Monge–Ampère 可解性](../Kahler/MongeAmpere/PositiveSlopeEquation.lean) | [Calabi–Yau](https://github.com/wxkj99/calabi-yau/blob/91b1ddf000c7028bc42ae6102eba0e2042eb37ff/Comparator/Challenge.lean#L49-L55)处理归一化的给定密度 $e^F$。这里要求对任意光滑 $F$ 和每个 $k>0$ 解出含未知量的 $e^{F+k\psi}$。[MAKH 的 solve](https://github.com/YijieMiao/AlmostHermitianMA-Lean/blob/fcbe2e3cb1556454cc6346fcf4466dfc6b2ba100/DiniEndpoint/ABAUXSolve.lean#L101-L111)覆盖正斜率。在[单独的求解器构建](../scripts/solver/README.md)中已由该定理证明本项目的 `YauEquation`。 |
| [热解存在](../Kahler/Heat/RiemannianHeat.lean)和 [Harnack](../Kahler/Heat/RiemannianHarnack.lean) | [热半群](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Analysis/Heat/Smoothing/Scalar/HeatFlow.lean#L2431)须对齐本项目的完备化体积、实 Laplacian、正时间光滑性与 $L^2$ 初迹。[非负 Ricci 的 Harnack](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Analysis/Parabolic/Harnack/LiYauHarnack.lean#L448)只处理 $K=0$，本项目允许 $\mathrm{Ric}\ge -K g$。 |
| [球估计](../Kahler/RiemannianBalls.lean)和[柱体均值](../Kahler/Heat/CylinderMean.lean) | [Bishop–Gromov 比较](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Comparison/Volume/BishopGromovNonpositiveLocal.lean#L634-L649)可用于体积比。还需指定的指数常数、双倍球上的局部 $L^1$ Poincaré 不等式及乘积柱上的 Li–Schoen 估计。 |
| [零初值抛物方程](../Kahler/Parabolic/ParabolicSchauderReference.lean) | [经典 Schauder 估计](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Analysis/Parabolic/Euclidean/Nondivergence/ClassicalSchauder.lean#L546)针对已有的解。本项目还要求存在性，右端假设为时空一致连续并具有统一的空间 Hölder 界。 |
| [带权 $\bar\partial$](../Kahler/Dbar/WeightedDbarVolume.lean) | [欧氏标量权定理](https://github.com/callitanything/l2-extension-lean/blob/47deb42832d3d83cd31797814ad262438bfa878f/vendor/PaperLib/Analysis/SeveralComplexVariablesDbar/PseudoconvexHormander.lean#L325-L338)用 $c(z)I$ 和 $\lvert G\rvert^2/c(z)$。这里需在曲率下界 $\delta A(z)$ 下保留 $A(z)^{-1}$ 对应的对偶范数和 $1/\delta$。 |
| [熵 Sobolev](../Kahler/Sobolev/EntropySobolevReference.lean)与 [$W^{3,q}$](../Kahler/MongeAmpere/W3Reference.lean) | [固定度量的紧流形 Sobolev 不等式](https://github.com/wxkj99/calabi-yau/blob/91b1ddf000c7028bc42ae6102eba0e2042eb37ff/CalabiYau/Geometry/Kahler/Sobolev/Compact.lean#L24)未给出熵控制下的变度量统一常数。还需要固定 $q=4n$，先给背景和 $W^{1,q}$ 上界，再为所有符合条件的解统一选常数。 |
| [势空间路径下界](../Kahler/PathDistance/D1PathBound.lean)、[极小性](../Kahler/Energy/CscKMinimum.lean)和[模群唯一性](../Kahler/Energy/CscKUniqueness.lean) | [WeightedYTD 的距离](https://github.com/david44hello/paper_weighted_extremal_metrics_kahler_classes/blob/f259b0441c536e25c9094a833411fb4eb9f3e744/lean/WeightedYTD/Defs/Metric.lean#L211-L237)针对环面不变势。这里需要一般光滑路径的统一长度下界及 cscK 度量的两个静态结论。在光滑主定理中三项仅用于收敛。独立的窗口矩估计也使用距离下界。 |

### 核对主线的量词

- 曲线只在背景上使用实热解。高维的 [`SpatialInputs`](../LCMA/Spatial.lean) 需要球比较、实热解和 Harnack、带矩阵权的 $\bar\partial$、柱体均值四项。热解对同一球图册中的每个满足光滑条件的度量分别给出。初值连续且对完备化的未归一化黎曼体积平方可积。只引用正时间光滑性、热方程和强 $L^2$ 初迹。Harnack 对严格正解使用。柱体均值的常数先于度量、曲率下界、闭区间、球心和测试选定，要求端面零测度，单位球球心到两端面距离至少为 $5$。
- [Demailly 推论 5.3](https://www-fourier.univ-grenoble-alpes.fr/~demailly/manuscripts/trieste.pdf#page=33) 取带光滑 PSH 穷竭的连通域、平凡线丛、光滑正定 Kähler 形式 $\omega=i\partial\bar\partial P$ 及 $C^2$ 权 $\varphi$，要求 $2i\partial\bar\partial\varphi\ge\delta\omega$ 且 $\delta>0$。对分布闭、有限加权能量的 $(n,1)$ 形式求解。两侧的能量均取 $e^{-2\varphi}\omega^n/n!$，估计平方范数的系数是 $1/\delta$。[局部可积奇异权](../Kahler/Dbar/SingularMetricEstimate.lean)及其[坐标转换](../Kahler/Dbar/SingularChartEstimate.lean)仅供直接处理对数极点时选用。
- [Lunardi 5.1.4(iv)](https://doi.org/10.1007/978-3-0348-0557-5_6) 用于 $\mathbb R^{2n}$ 上的自治实对称一致椭圆矩阵场，系数有界且为 $\beta$-Hölder。每个系数场对应一个常数，对所有时空一致连续、具有统一空间 $C^\beta$ 界的右端，在 $[0,1]$ 上给出零初值有界经典解及各二阶空间导数的空间 $C^\beta$ 范数和的上界。方程在 $0<t\le1$ 成立。光滑主线取 $\beta=1/4$，曲线另取 $1/2$。
- 高维 [熵 Sobolev](https://arxiv.org/pdf/2612.34995v1#page=2) 固定顶次幂质量为一的背景，取 $s=2n$、$\chi=1+1/(2n)$。给定熵上界后取常数，再选移动度量和实 $C^1$ 测试。熵为 $\int|\log\rho|^s\,d\mu$，$\mu$ 为移动概率体积，$\rho$ 是相对单位背景的严格正密度，无需共同正下界。混合交数因子在不等式中保留。[三阶估计](https://arxiv.org/pdf/1004.0543v2#page=14)对固定背景、$q=4n$ 和 $K>0$ 先取 $L$。对有解且已归一化的光滑数据，要求对数密度满足 $\|F\|_{W^{1,q}}\le K$，存在一个零均值解满足 $\|\varphi\|_{W^{3,q}}\le L$。同类势的唯一性把这个界传给实际解。
- 在球图细化上，两种维数都要用正负两支 Ricci 背景上的正斜率方程，高维另用背景本身的方程。收敛部分的 [Darvas 下界](https://arxiv.org/pdf/1409.2072v2#page=25)在原形式的单位体积倍数上先选 $C>1$，再对每条光滑路径比较两个端点的 $L^1$ 差之和与 $C$ 倍路径长度。[极小性和模群唯一性](https://arxiv.org/pdf/1405.0401v3#page=3)保留原背景。[properness](../Kahler/FormProper.lean) 要求在零能量切片上 Mabuchi 能量有共同下界，且 $d_1$ 轨道距离趋于无穷时能量也趋于无穷。

## 可独立调用的流估计

| 已有数据与目标 | 所需前提 |
| --- | --- |
| [实数阶体积矩](C0Estimate/ManifoldMoments.lean) | 给定零能量光滑解。只用背景热解、指数 $1/4$ 的 Lunardi 定理与两支罚方程。衰减系数 $A>0$ 由背景确定。对每个实数 $p>1$，先定时长、初始 $J+\mathrm{Ent}$ 上界与 $\log\int e^{p(F_0-AU_0)}d\mu_b$ 上界，再对所有这些解统一控制 $0\le t<T$ 的密度矩。 |
| [模群窗口](Properness/WindowTransfer.lean) | 对全时零能量解，另给出距离比较与 properness。先选同一列自同构，再对各 $p>1$ 选常数。每个闭窗口 $[j,j+2]$ 内使用同一自同构。 |
| [接触集等式](C0Estimate/ContactCorollary.lean) | 体积矩和主线使用[罚方程证明的测度上界](../Kahler/Pluripotential/EnvelopeDomination.lean)。独立恢复精确等式时，在选定的背景上另用 [Di Nezza–Trapani 定理 1](https://arxiv.org/pdf/1912.12720#page=2) 的[限制公式](../Kahler/ContactRestriction.lean)。障碍为 $C^2$ 且弱 Laplacian 有界。对不超过障碍的连续 PSH 势，比较两测度在相等集合上的限制。 |
| [短时解](ShortTime/ManifoldStrong.lean)及[普通 Hölder 初值](ShortTime/ManifoldClassicalInitial.lean) | 只用球图册的背景热解和指数 $\beta$ 的 Lunardi 定理。初值为正定扰动。在 $h^{2,\beta}$ 中求解，两种规范有共同正时间区间。普通 $C^{2,\alpha}$ 初值取 $0<\beta<\alpha<1$，解路径和速度对初值光滑依赖。[端点例子](../Kahler/HolderSpaces/ClassicalHolderEndpoint.lean)说明普通初值不能直接嵌入同指数的小 Hölder 空间。 |
| [普通初值的全时标量方程](ShortTime/ClassicalInitialEquation.lean) | 先选 $q>2n$ 且 $\beta<1-2n/q$，再给出 `GlobalReferences`。高维把三阶估计改用此 $q$，曲线第二个 Lunardi 指数改为 $1-2/q$。压力满足 $\int e^{P_t}d\mu_b=1$。全时解先于极限的比较前提和 properness 选定。指定 cscK 背景附近的局部稳定性无需 properness。 |

[轨道投影](Stability/Projection/README.md)中的投影唯一性与勾股不等式另用 [三项测地线结论](../Kahler/PathDistance/MabuchiReferences.lean)。光滑主线不导入这个分支。

## 静态 LCMA 的前提

[静态入口](StaticEstimates/StaticLCMA.lean) `manifold_lcma` 在原图册上使用 `LCMAReferences`。所有维数都用指数 $1/2$ 的 Lunardi 定理。曲线另用背景热解，高维另用 `SpatialInputs`、单位背景的熵 Sobolev 与背景正斜率方程。这里无需两支罚方程、三阶估计或流。对[已给的弱解](../LCMA/SourceError.lean)，$u$ 逐图属于 $W^{1,2}$，以背景概率测度 $\mu_b$ 取零均值，$f$ 的可积性和弱方程使用移动概率测度。先给密度界 $0<\ell\le\omega_g^n/\omega_b^n\le\Lambda$，再为所有光滑同类度量、源项和解取共同常数。

| 独立结论 | 在上述静态入口之外需要什么 |
| --- | --- |
| [有界势的幂测度控制](../LCMA/BoundedPower.lean) | 允许不连续。有界相对 PSH 势的概率顶次幂由所有光滑递减逼近的弱极限刻画。[递减逼近](../LCMA/BoundedRegularization.lean)可从正斜率方程构造。[唯一测度](../LCMA/BoundedMeasure.lean)已由[递减能量和差商](../Kahler/Pluripotential/DecreasingMeasure.lean)构造，允许极限不连续。高维用 [Dinew 定理 5.1](https://arxiv.org/pdf/0705.0974v1#page=11) 的 `BoundedDinew` 版本，取光滑背景参照测度、一个有界势、一个光滑势和 $k=1$。曲线直接用顶次幂。一般有界势给出本质上界。若辅助势连续，可用[连续势的混合不等式](../LCMA/MixedPower.lean)经[幂测度换算](../LCMA/PowerSource.lean)取得[连续模和 Hölder 估计](../LCMA/PowerCorollaries.lean)。 |
| [容量条件 (A)](../LCMA/ConditionA.lean) | 对 $0<\lVert r\rVert_n<\infty$，按[定义 5.10](https://arxiv.org/pdf/2612.44063v1#page=51)给定归一化残差幂的严格正的光滑 $L^1$ 逼近列、严格伪凸图覆盖和共同容量控制。只归一化极限，逼近列无需共同正下界。每个图带局部测度算子，可用[局部顶次幂定理](../Kahler/Pluripotential/LocalContinuousWedgeProduct.lean)配备。外引 [Kołodziej §2.3 和定理 2.4.2](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6558-11511_2006_Article_BF02392879.pdf#page=13) 的连续解和振幅上界。固定覆盖和容量数据后取常数，再选择密度。高维另用连续势的混合不等式。 |
| [$p>n$ 的源项](StaticEstimates/ManifoldLp.lean) | [Kołodziej 的 $L^r$ 特例](../Kahler/ContinuousDensitySolve.lean)取 $r>1$、质量 $V=\int\omega_b^n$ 和 $r$ 次矩至多 $2^r V$。高维同样用连续势混合不等式。两种 Kołodziej 接口均要求先取振幅界，再选密度。 |
| [曲线的对数模](StaticEstimates/ManifoldCurveLog.lean) | 另给固定背景的 Li–Yau 估计。对数矩阶数 $m>1$ 时取指数 $m-1$，$m=1$ 时给出连续代表。 |
| [高维对数模](StaticEstimates/ManifoldHigherLog.lean) | 在投影复维 $n-1$ 使用局部 Bedford–Taylor 顶次幂、[次水平集比较和相对极值支集](../Kahler/RelativeReferences.lean)、[上正则化例外集容量为零](../LCMA/DomainAverage.lean)、[连通域上的极大性](../Kahler/DomainMaximal.lean)和[加权下降收敛](../Kahler/WeightedBedfordTaylor.lean)。[截断可取负无穷的竞争者](../Kahler/MaximalTruncation.lean)和[从连通分支推广到任意开集](../Kahler/ConnectedMaximal.lean)均有 Lean 证明。几何平均体积界由这些输入导出。对数矩阶数 $m>n-1$ 时取指数 $(m-n+1)/n$。 |
| [线性化超势](StaticEstimates/ManifoldSuperPotential.lean) | 另用 [Gilbarg–Trudinger 定理 6.17](https://link.springer.com/book/10.1007/978-3-642-61798-0) 的[欧氏球版本](../Kahler/SmoothInterior.lean)。实对称系数在闭包上连续有界、一致正定，球内光滑。$C^2$ 解满足 $\sum a^{ij}D_{ij}u=cu-f$，$c$ 为任意实常数，$f$ 光滑，则解在球内光滑。[权重与椭圆下界](../Kahler/SmoothLaplace.lean)和[特殊化到体积比](../LCMA/SmoothElliptic.lean)在 Lean 中证明。无需边界条件或跨度量统一的椭圆比。 |

[容量条件的单位换算](../LCMA/ConditionA.lean)将相对容量 $c$ 和概率体积分别乘 $2^n$ 和 $V$。若原控制函数为 $Ac/h(c^{-1/n})$，换算后取 $A'=VA/2^n$、$h'(y)=h(2y)$。换回本库的 $i\partial\bar\partial$ 时，辅助势及振幅上界同乘 $2$。

[混合控制的严格性](../LCMA/MixedExample.lean)与[对数指数的临界例子](../LCMA/LogTorus.lean)直接在平坦商空间上构造，无需容量或混合不等式前提。[实椭圆内点矩估计](../Kahler/InteriorLpReference.lean)中的矩阵定义用于描述光滑正则性的系数，超势定理没有额外要求 GT 9.11 的 $L^p$ 估计。[迹、连续模和距离测试的判别](../LCMA/DistanceCriterion.lean)在给定逐片 Poisson 解算子后独立推出。PCF 的光滑主证明调用[迹控制下的压力估计](Continuation/PressureModulus.lean)。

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
