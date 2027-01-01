# Pseudo-Calabi flow · Lean 4 · 0.1.0-rc1

本版覆盖 [Tian–Zheng §6 的定理 6.5 和 6.6](https://arxiv.org/pdf/2612.44063v1#page=74) 的光滑初值情形。**Lean 证明保留了下表列出的文献前提。** 这些命题通过显式参数传入。读者可以用一条导入命令检查端到端的定理类型和证明。

```lean
import PCF.Main

#check PCF.Flow.manifold_global_and_limit
#check PCF.Flow.manifold_curve_global_and_limit
#check PCF.Flow.manifold_higher_global_and_limit
#check PCF.Flow.TangentFlow.curvatureAt
#print PCF.Flow.TangentLimit
```

## 结论与范围

设 $M$ 是正复维的紧连通复流形，背景 $g$ 与光滑初始 Kähler 度量 $g_0$ 同类。Lean 用两个基本二形式之差具有 de Rham 原始形式表达同类。给出存在部分的文献前提后，[统一定理](Flow/ManifoldTheorems.lean) 给出全时光滑度量流 $m$ 与零 Aubin–Mabuchi 能量势 $U$。时间从零开始。

- 度量解唯一性比较在共同非负时间区间上与背景同类、联合光滑至初时的解。[同类条件](Flow/MetricPath.lean) 和 [迹方程](Flow/MetricEquation.lean) 一起定义度量演化。竞争解无需给定势。此处不主张任意弱解唯一。
- `TangentFlow.pressure` 给出每个时刻唯一的移动平均为零的压力。[压力规范](Flow/PressureGauge.lean) 与 [式 (6.4)](Main.lean) 对应同一个 $U$。速度 $v=\partial_tU$ 满足 $\Delta_{m(t)}v=\bar S-S_{m(t)}$ 和零移动平均。在 $t=0$ 取右导数。[混合幂能量](Flow/MixedEnergy.lean) 给出势和极限的同一规范。
- 对**同一条流**加入三项静态文献前提和 [定义 6.1](https://arxiv.org/pdf/2612.44063v1#page=71) 的模群 properness，得到同类光滑 cscK 极限 $g_\infty$ 和势 $\psi$。先选一个 $\delta>0$，再对每个整数 $k\ge0$ 选择 $C_k\ge0$。对所有 $t\ge0$ 有

$$
\|U(t)-\psi\|_{C^{k+2}(g)}
+\|\omega_{m(t)}-\omega_{g_\infty}\|_{C^k(g)}
\le C_k e^{-\delta t}.
$$

[协变范数](../Kahler/CovariantNorm.lean) 固定背景。`ProperModulo` 在由 $g$ 的局部势构造的 `Form.metric b` 上表述，包括能量全局下界及 $d_1$ 轨道距离趋于无穷时能量趋于无穷的条件。见 [定义](../Kahler/FormProper.lean) 和 [模型换算](Flow/FormProperness.lean)。全时存在的证明独立于这些收敛条件。

## 外引边界

[复维一入口](Flow/CurveTheorems.lean) 与 [高维入口](Main.lean) 将每项前提展开。[按维数拆分](Flow/ReferencesByDimension.lean) 说明它们如何给出公共输入。对应的 Lean 类型可以通过 [MainStatements](../scripts/MainStatements.lean) 逐条打印。

| 使用范围 | Lean 前提和文献位置 | 具体用法 |
| --- | --- | --- |
| 两种维数 | [RiemannianHeat](../Kahler/RiemannianHeat.lean) · [Grigor’yan 4.6 与 (4.4)](https://www.math.uni-bielefeld.de/~grigor/anman1.pdf#page=105) | 背景实热解。高维在球图上对各度量使用 |
| 两种维数 | [Lunardi](../Kahler/Lunardi.lean) · [5.1.4(iv)，(5.1.20)](https://doi.org/10.1007/978-3-0348-0557-5_6) | 全空间、零初值、实维 $2n$。取 $\beta=1/4$，曲线另取 $1/2$ |
| 两种维数 | [YauEquation](../Kahler/YauEquation.lean) · [Yau §6 引理 2](https://doi.org/10.1002/cpa.3160310304) | 两个带符号背景上的罚方程，高维还使用辅助方程 |
| $n\ge2$ | [BallReference](../Kahler/RiemannianBalls.lean) · [HKP 命题 2.2 的证明与 (2.4)](https://ems.press/content/serial-article-files/33588#page=15) | Ricci 下界下的两条球估计 |
| $n\ge2$ | [LiYauReference](../Kahler/RiemannianHarnack.lean) · [Li–Yau 2.3](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6384-11511_2006_Article_BF02399203.pdf#page=17) | 无边界情形，对正时间的正热解取 $\alpha=2$ |
| $n\ge2$ | [DemaillyPoint](../Kahler/DemaillyPoint.lean) 与 [DemaillyC2](../Kahler/DemaillyC2.lean) · [Demailly 5.3、12.6、12.9](https://www-fourier.univ-grenoble-alpes.fr/~demailly/source_files/pdf/trieste.pdf) | 点延拓及带权 $\bar\partial$，分别用 Lebesgue 体积和 $\omega^n/n!$ |
| $n\ge2$ | [LiSchoen](../Kahler/CylinderMean.lean) · [Li–Schoen 1.1、2.1](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6362-11511_2006_Article_BF02392380.pdf#page=4) | 闭柱上的局部均值估计 |
| $n\ge2$ | [NashSobolevAt](../Kahler/NashReference.lean) · [Guo–Song–Sturm 1.1](https://arxiv.org/pdf/2612.34995v1#page=2) | 单位背景，熵阶数 $2n$，增益 $1+1/(2n)$。阈值先于常数 |
| $n\ge2$ | [ChenHeReference](../Kahler/ChenHeReference.lean) · [陈–何 (4.2) 及上一行](https://arxiv.org/pdf/1004.0543#page=14) | 可解光滑密度，$q=4n$。固定背景和上界后先取常数，再取时间切片 |
| 仅收敛 | [DarvasPathBound](../Kahler/DarvasPathBound.lean) · [Darvas 4.17、5.5](https://arxiv.org/pdf/1409.2072v2#page=25) | 单位顶次幂体积，光滑路径的 $L^1$ 长度下界 |
| 仅收敛 | [BermanMinimum](../Kahler/BermanMinimum.lean) 与 [BermanUniqueness](../Kahler/BermanUniqueness.lean) · [Berman–Berndtsson 推论 1.2 和定理 1.3](https://arxiv.org/pdf/1405.0401v3#page=3) | cscK 极小性及同类 cscK 度量模恒等连通分支唯一性 |

## 证明路径

[陈–郑](https://arxiv.org/abs/1004.2663v3) 的短时解使用上表热解和 Schauder 外引。零阶与密度估计接入 [光滑 LCMA 压力估计](LCMA/Spatial.lean)，再由 [程–田第四节](https://arxiv.org/abs/2603.19405v1) 的 [高阶估计](ChengTian/Higher.lean) 控制延拓。[统一重启](Flow/RestartSmoothing.lean) 和 [高阶控制](Flow/CoverHigher.lean) 给出收敛所需的正则性。[存在与极限](Flow/MetricProblem.lean) 分开调用这些结果。

陈–郑文章引用的第三方定理可保留为有来源的参数。独立的低正则性差商路线用到 GT 9.11、Lieberman 7.22，光滑主定理没有这两项输入。第一版不覆盖全部弱势、陈–郑第 7 节最近点投影的全部细节或各篇论文的所有独立结论。

## 复核方法

在包含 `lakefile.toml` 的目录执行。版本由 [lean-toolchain](../lean-toolchain) 和 [lake-manifest.json](../lake-manifest.json) 固定。首次构建可先获取 mathlib 缓存。

```sh
lake exe cache get
sh scripts/check-main.sh
lake env lean scripts/MainStatements.lean
```

[快速检查](../scripts/check-main.sh) 将构建警告视为错误，运行 [主线审计](../scripts/MainAudit.lean)，核对定理类型和关键证明依赖，检查整个本地导入闭包的公理，再重放入口模块。`sh scripts/check-main.sh --fresh` 会从空内核环境重放入口及其依赖，耗时和内存需求较高。独立源码包还可以在解压目录运行 `shasum -a 256 -c SHA256SUMS`。

公理白名单为 `propext`、`Classical.choice`、`Quot.sound`。检查结果只保证形式化陈述相对于其前提成立，文献前提与原文是否相符仍需数学审阅。
