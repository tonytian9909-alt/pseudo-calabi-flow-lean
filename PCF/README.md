# 从初始度量到指数收敛

[统一定理](Flow/ManifoldTheorems.lean)的前半部分给出度量路径 $m$ 和规范势 $U$，后半部分在相同的 $m,U$ 上陈述极限。要看这两个量如何贯穿证明，可从 [MetricProblem](Flow/MetricProblem.lean) 的 `global_and_limit` 开始。要看排除有限寿命的最短论证，可直接读 [long_time_of_density](Continuation/LongTime.lean)。

## 一、构造局部解

[度量方程](Equation/MetricEquation.lean)和[势方程](Equation/Pressure.lean)通过同一个速度联系起来。设 $\omega_0$ 是背景形式，$F$ 是对数体积比，$P$ 满足移动平均为零。在零能量规范下，

$$
\Delta_\varphi P=\bar S-\operatorname{tr}_{\omega_\varphi}\operatorname{Ric}(\omega_0),
\qquad
\partial_t U=F+P-\langle F\rangle_{\omega_\varphi}.
$$

[压力规范](Equation/PressureGauge.lean)处理加法常数，[压力变号与重新定心](Equation/Poisson/CoverPressure.lean)处理局部求解使用的相反符号。由此得到 $\Delta_\varphi\partial_t U=\bar S-S_\varphi$。[混合幂公式](Equation/MixedEnergy.lean)固定势与极限的能量规范。

[线性逆估计](Linearization/InverseEstimate.lean)控制带非局部项的演化方程。[局部存在](ShortTime/Existence.lean)给出邻近初值的共同存在时间，[重叠区间上的唯一性](ShortTime/Cauchy.lean)允许把局部解[拼接为极大解](ShortTime/MaximalSolution.lean)。

## 二、排除有限最大时间

假设最大时间为 $T<\infty$。以下各步都在开右端的时间区间上进行，无需先定义 $U(T)$。

1. [密度矩](C0Estimate/CoverDensityMoments.lean)控制[势和压力的零阶大小](C0Estimate/CoverZeroth.lean)。[等待时间估计](C0Estimate/CoverWaiting.lean)再给出 $F$ 的点态界。对 $t\ge T/2$ 使用长度 $T/2$ 的滑动窗口及 $T/4$ 的等待时间，和早期的紧区间界合并，得到 [`Estimates.finite_density`](Continuation/LongTime.lean)。
2. [独立的 LCMA 估计](../LCMA/README.md)控制右端被迹支配的泊松解。[压力连续模](Continuation/PressureModulus.lean)把右端估计用于 $P$，得到在整个族上一致的 Hölder 指数和常数。
3. [压力近似与梯度估计](W1pEstimate/README.md)给出 $F$ 的内点 $W^{1,p}$ 控制。主证明使用共同连续模。另一条小 $F$ 分支可以单独复用。
4. [移动度量与背景度量的比较](W1pEstimate/Static/Comparison.lean)和[势的椭圆估计](Continuation/PotentialEstimate.lean)给出[统一的内点 $C^{2,\alpha}$ 界](Continuation/W1pToC2Alpha.lean)。[重启判据](Continuation/RestartCriterion.lean)据此在 $T$ 之前重启，使新解越过 $T$。由[唯一性和极大性](Continuation/LongTime.lean)排除有限寿命。

[有限时间估计的组合](Flow/FiniteTimeEstimates.lean)使用同一个概率体积和同一个压力模型。[全时解](Flow/Unified.lean)的构造至此完成，无需 properness。

另有[曲率延拓推论](Continuation/RicciContinuation.lean)。由 $|\bar S-S_t|\le L$ 得 $|F(t,x)-F(0,x)|\le Lt$，再接第 2 至 4 步。双侧 Ricci 界 $-Kg_t\le \operatorname{Ric}_t\le Kg_t$ 允许取 $L=|\bar S|+nK$。统一高阶界取在 $[s,T)$，其中 $s>0$。[测试](../scripts/CheckContinuation.lean)检查端点不可微和负 Einstein 常数两种情形。

## 三、在同一条解上证明收敛

| 步骤 | 数学作用 | 关键文件 |
| --- | --- | --- |
| 高阶正则化 | 在共同的正等待时间后控制势和速度的各阶导数 | [局部 Schauder 提升](CkAlphaEstimate/SchauderBootstrap.lean) · [统一重启估计](CkAlphaEstimate/RestartSmoothing.lean) |
| 模群 properness | 把轨道距离的控制转成经自同构拉回后的统一时间窗估计 | [轨道距离](Properness/FormProperness.lean) · [时间窗](Properness/Windows.lean) |
| 提取极限 | 沿一列时刻让速度的 Dirichlet 能量趋于零，再用曲率估计和紧性得到拉回后的 cscK 聚点 | [能量变分](Dissipation/CoverEnergyVariation.lean) · [聚点](Convergence/Limit.lean) |
| 局部稳定性 | 利用谱隙控制速度衰减，把子列信息提升为整条尾部的收敛 | [谱判据](Stability/SpectralCriterion.lean) · [稳定性](Stability/LocalStability.lean) |
| 返回原坐标 | 得到原始度量和规范势的协变范数估计，并处理初始时间区间 | [原坐标](Flow/OriginalProblem.lean) · [协变导数](Convergence/CovariantLimit.lean) · [初始区间](Convergence/InitialLimit.lean) |

[最终陈述](Flow/ManifoldTheorems.lean)先选一个指数衰减率，再对每一阶选择常数。复维一与高维所用的[外部前提](Release.md)分别在[曲线入口](Flow/CurveTheorems.lean)和[高维入口](Main.lean)展开。

## 四、到 cscK 轨道的投影

[独立入口](Projection.lean)给出最近势、连续性、空间界、自同构界以及重心化后的低能量估计。[详细证明](Stability/Projection/README.md)区分投影的唯一性与提升的选择。此分支与上面的固定坐标稳定性共用正时间估计。

## 初值正则性、密度矩和接触集

下列结果可以单独导入 `PCF.Applications`。所有附加文献输入按结论分开，光滑解的延拓无需接触集等式。

| 输入与结论 | Lean 入口 |
| --- | --- |
| 对每个实数 $p>1$ 给出有限时间的密度矩估计，系数 $A$ 在选 $p$ 之前固定 | [manifold_volume_form](C0Estimate/ManifoldMoments.lean) |
| 在 properness 下，移动时间窗上的所有 $p>1$ 共用一列自同构，每阶矩的界允许依赖 $p$ | [manifold_window_moments](C0Estimate/ManifoldMoments.lean) |
| 两种符号的障碍在接触集上的精确测度等式 (6.20)，单独使用接触限制定理 | [ContactEstimates.contact_eq](C0Estimate/ContactCorollary.lean) |
| 普通 $C^{2,\alpha}$ 标量初值、初时右导数、指数规范的压力和同一条流的收敛 | [manifold_classical_flow](ShortTime/ClassicalInitialEquation.lean) |
| 短时光滑依赖与 cscK 附近的稳定性 | [manifold_classical_short_time 和 manifold_classical_stability](ShortTime/ManifoldClassicalInitial.lean) |

初值满足 $0<\alpha<1$ 且扰动后的形式正定。先取任意 $0<\beta<\alpha$，再选 $q>2n$ 使 $\beta<1-2n/q$。初值按普通 $C^{2,\alpha}$ 范数度量，轨道在小 Hölder 空间 $h^{2,\beta}$ 中连续。局部例子 $f''(x)=|x|^\alpha$ [说明同指数嵌入的障碍](../Kahler/HolderSpaces/ClassicalHolderEndpoint.lean)。这个例子只排除该嵌入方法，不能据此断言同指数的所有解概念都不成立。

静态流形结果可单独导入 `PCF.StaticEstimates`。[开头的弱解估计](StaticEstimates/StaticLCMA.lean)和[线性化超势入口](StaticEstimates/ManifoldSuperPotential.lean)共用投影 Poisson 求解器。
