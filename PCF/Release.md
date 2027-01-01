# 主定理、适用范围和外部前提

本版处理紧连通 Kähler 流形上的光滑初值。[证明路线](README.md)列出从局部解到极限的各步。下表中的外部结果通过显式参数传入。用下面的命令可检查定理类型和具体结论。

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

## 结论与范围

设 $M$ 是正复维的紧连通复流形，背景 $g$ 与光滑初始 Kähler 度量 $g_0$ 同类。Lean 用两个基本二形式之差具有 de Rham 原始形式表达同类。给出存在部分的文献前提后，[统一定理](Flow/ManifoldTheorems.lean) 给出全时光滑度量流 $m$ 与零 Aubin–Mabuchi 能量势 $U$。时间从零开始。

- 度量解唯一性比较在共同非负时间区间上与背景同类、联合光滑至初时的解。[同类条件](Equation/MetricPath.lean) 和 [迹方程](Equation/MetricEquation.lean) 一起定义度量演化。竞争解无需给定势。此处不主张任意弱解唯一。
- `TangentFlow.pressure` 给出每个时刻唯一的移动平均为零的压力。[压力规范](Equation/PressureGauge.lean) 与 [曲率方程](Main.lean) 对应同一个 $U$。速度 $v=\partial_tU$ 满足 $\Delta_{m(t)}v=\bar S-S_{m(t)}$ 和零移动平均。在 $t=0$ 取右导数。[混合幂能量](Equation/MixedEnergy.lean) 给出势和极限的同一规范。
- 对**同一条流**再假设三项静态文献前提成立，且 Mabuchi 能量满足[模自同构群的 properness 条件](https://arxiv.org/pdf/2612.44063v1#page=71)，得到同类光滑 cscK 极限 $g_\infty$ 和势 $\psi$。先选一个 $\delta>0$，再对每个整数 $k\ge0$ 选择 $C_k\ge0$。对所有 $t\ge0$ 有

$$
\|U(t)-\psi\|_{C^{k+2}(g)}
+\|\omega_{m(t)}-\omega_{g_\infty}\|_{C^k(g)}
\le C_k e^{-\delta t}.
$$

[协变范数](../Kahler/Covariant/CovariantNorm.lean) 固定背景。`g.toForm.ProperModulo` 在输入背景的原始有限覆盖上表述，包括能量全局下界及 $d_1$ 轨道距离趋于无穷时能量趋于无穷的条件。见[定义](../Kahler/FormProper.lean)、[局部势图册的等价性](../Kahler/LocalProper.lean)和[模型换算](Properness/FormProperness.lean)。全时存在的证明独立于这些收敛条件。

[收敛的三项静态比较](Flow/OriginalReferences.lean)使用同一个 `g.toForm`。Darvas 下界取[单位体积倍数](../Kahler/PathDistance/LocalUnitD1.lean)。两项 Berman–Berndtsson 比较保留原背景。[流与极限的规范势](Flow/OriginalEnergy.lean)由原始矩阵等式和零能量条件唯一确定。

### 实坐标接口和曲率延拓

[正斜率方程的两种写法](../Kahler/MongeAmpere/PositiveSlopeVolume.lean)在保持同一势函数和右端的条件下等价。[实坐标变换](../Kahler/MongeAmpere/RealVolumeFrame.lean)和[切丛度量](../Kahler/ModelMetric.lean)允许使用不同的模型范数。两个 `_of_volume` 入口只替换 Monge–Ampère 可解性的表述，其他前提和结论保持不变。

[曲率延拓](Continuation/RicciContinuation.lean)单独处理开右端区间。若标量曲率与其平均值之差的绝对值有界，就能通过密度与压力估计延拓。双侧 Ricci 界是其推论。全时存在的证明不要求先给曲率界。

## 外引边界

下表列出默认入口的参数。其中正斜率 Monge–Ampère 方程另外有[独立的 Lean 证明](../scripts/solver/README.md)。默认构建保留该参数，便于核对两个依赖环境之间的精确接口。

[点延拓](../Kahler/Dbar/ChartPointExtension.lean)由上游超平面延拓定理推出，已从高维入口和空间估计的输入中删除。下表保留独立的带权 $\bar\partial$ 估计。

[复维一入口](Flow/CurveTheorems.lean) 与 [高维入口](Main.lean) 将每项前提展开。[按维数拆分](Flow/ReferencesByDimension.lean) 说明它们如何给出公共输入。对应的 Lean 类型可以通过 [MainStatements](../scripts/MainStatements.lean) 逐条打印。

| 使用范围 | Lean 前提和文献位置 | 具体用法 |
| --- | --- | --- |
| 两种维数 | [RiemannianHeat](../Kahler/Heat/RiemannianHeat.lean) · [Grigor’yan 4.6 与 (4.4)](https://www.math.uni-bielefeld.de/~grigor/anman1.pdf#page=105) | 背景实热解。高维在球图上对各度量使用 |
| 两种维数 | [Lunardi](../Kahler/Parabolic/ParabolicSchauderReference.lean) · [5.1.4(iv)，(5.1.20)](https://doi.org/10.1007/978-3-0348-0557-5_6) | 全空间、零初值、实维 $2n$。取 $\beta=1/4$，曲线另取 $1/2$ |
| 两种维数 | [YauEquation](../Kahler/MongeAmpere/PositiveSlopeEquation.lean) · [Yau §6 引理 2](https://doi.org/10.1002/cpa.3160310304) | 两个带符号背景上的罚方程，高维还使用辅助方程 |
| $n\ge2$ | [BallReference](../Kahler/RiemannianBalls.lean) · [HKP 命题 2.2 的证明与 (2.4)](https://ems.press/content/serial-article-files/33588#page=15) | Ricci 下界下的两条球估计 |
| $n\ge2$ | [LiYauReference](../Kahler/Heat/RiemannianHarnack.lean) · [Li–Yau 2.3](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6384-11511_2006_Article_BF02399203.pdf#page=17) | 无边界情形，对正时间的正热解取 $\alpha=2$ |
| $n\ge2$ | [DemaillyC2](../Kahler/Dbar/WeightedDbarVolume.lean) · [Demailly 5.3](https://www-fourier.univ-grenoble-alpes.fr/~demailly/manuscripts/trieste.pdf#page=33) | 带矩阵权的 $\bar\partial$，体积取 $\omega^n/n!$ |
| $n\ge2$ | [LiSchoen](../Kahler/Heat/CylinderMean.lean) · [Li–Schoen 1.1、2.1](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6362-11511_2006_Article_BF02392380.pdf#page=4) | 闭柱上的局部均值估计 |
| $n\ge2$ | [NashSobolevAt](../Kahler/Sobolev/EntropySobolevReference.lean) · [Guo–Song–Sturm 1.1](https://arxiv.org/pdf/2612.34995v1#page=2) | 单位背景，熵阶数 $2n$，增益 $1+1/(2n)$。阈值先于常数 |
| $n\ge2$ | [ChenHeReference](../Kahler/MongeAmpere/W3Reference.lean) · [陈–何 (4.2) 及上一行](https://arxiv.org/pdf/1004.0543#page=14) | 可解光滑密度，$q=4n$。固定背景和上界后先取常数，再取时间切片 |
| 仅收敛 | [DarvasPathBound](../Kahler/PathDistance/D1PathBound.lean) · [Darvas 4.17、5.5](https://arxiv.org/pdf/1409.2072v2#page=25) | 单位顶次幂体积，光滑路径的 $L^1$ 长度下界 |
| 仅收敛 | [BermanMinimum](../Kahler/Energy/CscKMinimum.lean) 与 [BermanUniqueness](../Kahler/Energy/CscKUniqueness.lean) · [Berman–Berndtsson 推论 1.2 和定理 1.3](https://arxiv.org/pdf/1405.0401v3#page=3) | cscK 极小性及同类 cscK 度量模恒等连通分支唯一性 |

## 文献定位

下列链接供核对定义、符号和估计使用。本文档中的外部前提与项目内部已证明的步骤分别列出。

- [局部存在、线性化、高阶正则性和稳定性](https://arxiv.org/abs/1004.2663v3)
- [零阶估计中的时间权重](https://arxiv.org/abs/2610.34340v1)
- [压力近似、梯度估计和延拓判据](https://arxiv.org/abs/2603.19405v1)
- [线性化复 Monge–Ampère 估计及长时间存在和收敛的陈述](https://arxiv.org/abs/2612.44063v1)

光滑主定理的适用范围限于上面给出的解类。[普通 Hölder 初值](ShortTime/ClassicalInitialEquation.lean)与[稳定性](ShortTime/ManifoldClassicalInitial.lean)有独立入口，轨道使用严格较低的指数。一般弱流的唯一性不在本版范围内。

## 复核方法

在包含 `lakefile.toml` 的目录执行。版本由 [lean-toolchain](../lean-toolchain) 和 [lake-manifest.json](../lake-manifest.json) 固定。首次构建可先获取 mathlib 缓存。

```sh
lake exe cache get
sh scripts/check-main.sh
lake env lean scripts/MainStatements.lean
```

[快速检查](../scripts/check-main.sh) 将构建警告视为错误，运行 [主线审计](../scripts/MainAudit.lean)，核对定理类型和关键证明依赖，检查整个本地导入闭包的公理，再重放入口模块。`sh scripts/check-main.sh --fresh` 会从空内核环境重放入口及其依赖，耗时和内存需求较高。独立源码包还可以在解压目录运行 `shasum -a 256 -c SHA256SUMS`。

公理白名单为 `propext`、`Classical.choice`、`Quot.sound`。检查结果只保证形式化陈述相对于其前提成立，文献前提与原文是否相符仍需数学审阅。
