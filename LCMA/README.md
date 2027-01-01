# 线性化复 Monge–Ampère 方程的 Hölder 估计

This library studies the linearized complex Monge–Ampère equation on families of Kähler metrics. Its imports are independent of the flow. Section 4 of the [paper](../paper/Formalization-of-Pseudo-Calabi-Flow-in-Lean.pdf) covers weak solvability, moduli of continuity, sharp examples and super-potentials. The [pressure estimate](../PCF/Continuation/PressureModulus.lean) applies the uniform trace bound to the flow.

这里研究一族椭圆方程。指标 $h$ 可以是任意参数，定理不要求时间导数、演化方程或某个流的解。单独构建可运行 `lake --wfail build LCMA`。

```lean
import LCMA

#check Kahler.pointExtension_scaled
#check Kahler.ComplexCover.pointL2
#check LCMA.SmoothClass.estimates
#check LCMA.CoverEstimates.of_smooth
#check LCMA.UniformResolvent.traceEstimate
#check LCMA.UniformDecay.poissonHolder
```

## 综述第四节的证明入口

本表对应 *Formalization of Pseudo-Calabi Flow in Lean*。先固定背景概率体积 $\nu$，记 $\mu_g=\rho\nu$，$L_g=\rho\Delta_g$。归一化是 $\int u\,d\nu=0$，相容性是 $\int f\,d\mu_g=0$。度量、右端和尺度均在体积比上下界及公共常数之后选取。$D$ 是平滑常数，$T$ 是迹障碍常数，$C$ 是连续逼近常数。

| 节 | Lean 入口 | 可直接使用的结论 |
| --- | --- | --- |
| 4.1 | [Linearization](Linearization.lean) · [TraceRegularity](TraceRegularity.lean) | 体积比的方向导数、共同正定区间及背景体积下的对称性。§4.1 的经典估计对 $C^2$ 解成立，指数 $\alpha\eta$，系数 $2(1+D)T$。 |
| 4.2 | [Solvability](Solvability.lean) · [SourceRegularity](SourceRegularity.lean) · [WeakEstimates](WeakEstimates.lean) | 单个尺度误差有限推出能量对偶条件。相容源项的有界、连续和 Hölder 解分别由单位尺度有限、误差趋零、幂次衰减刻画。 |
| 4.3 | [DistanceCriterion](DistanceCriterion.lean) · [DistanceMoment](DistanceMoment.lean) | 迹势、连续函数、距离函数三种测试等价。后者可换成对角一阶矩或单位 Lipschitz 球，后两次替换都不放大常数。 |
| 4.4 | [BoundedMeasure](BoundedMeasure.lean) · [MixedApplications](MixedApplications.lean) | 有界 PSH 势的顶次幂与一次混合测度各自唯一。混合支配可在光滑测试或 Borel 集上检验。最小余项为 $(\lvert f\rvert-A-KT_g)_+$。 |
| 4.5 | [ConditionA](ConditionA.lean) · [LpEstimates](LpEstimates.lean) · [UniformLp](UniformLp.lean) · [PowerCorollaries](PowerCorollaries.lean) | 容量单位转换、任意严格次临界指数、纯源与混合源的区别、逐尺度截断。 |
| 4.6 | [CurveLog](CurveLog.lean) · [HigherLog](HigherLog.lean) · [MixedExample](MixedExample.lean) · [LogObstruction](LogObstruction.lean) | 曲线与高维的对数模、混合条件严格更弱、在预先给定的任意正矩界下排除更强指数。反例使用平坦紧商上的周期测试，允许改变零测集上的值。 |
| 4.7 | [SuperEstimates](SuperEstimates.lean) · [SuperMetric](SuperMetric.lean) | 超势配对、双向误差、指定指数的对偶距离及差商等式。有限的最佳常数在唯一连续代表上取到。 |

### 从源项开始

在流形上用 [`PCF.Flow.manifold_lcma_sources`](../PCF/StaticEstimates/ManifoldSources.lean) 得到整族 `UniformSourceEstimates`。对每个可容许的度量，源项可解性要求且只要求移动均值为零以及 $-\rho f$ 在背景能量空间上定义连续泛函。证明先解 $(1-L_g)z=-\rho f$。常数测试给出 $\int z\,d\nu=0$，因而可以用零均值 Green 算子 $G=(-L_g)^{-1}$ 取 $u=z+Gz$。唯一性先在 $L^2(\nu)$ 中成立。满支撑性使两个连续代表处处相同。

- `SourceEstimates.solve_trace` 对可测的迹控制源项直接给出唯一连续弱解、每个尺度的误差和两个范数界。这里不需要额外给出解或其先验界。
- [IntegrableData](IntegrableData.lean) 在 $p>n$ 且 $p\ge 2$ 时从相容源项得到纯源和混合源的解，在 $n\ge 2$ 时同样处理条件 (A) 与超临界对数矩。仅对单个切片使用迹函数有界性，最终系数仍取自整族估计。
- 不在上述范围内时，原来的估计仍适用于给定的归一化弱解。例如曲线上 $1<p<2$、临界对数矩以及一般混合测度支配。只有零均值的任意 $L^1$ 源项未必定义能量对偶泛函。
- 正斜率方程、椭圆正则性、混合幂比较与容量定理按分支显式传入。[独立陈述检查](../scripts/CheckEllipticStatement.lean)从静态假设核对 (4.1)、(4.2)、零界与非零常数源项。

## 由迹控制源项

[Family 和 TraceEstimate](Trace.lean)固定对数体积比 $F_h$、逆迹 $T_h=\operatorname{tr}_{\omega_h}\omega_0$、背景均值和求解关系。在几何实现中，若 $|F_h|\le B$、$\Delta_h u=f$、$u$ 的背景均值为零且 $|f|\le K T_h$，则目标是

$$
\|u\|_\infty\le CK,\qquad |u(x)-u(y)|\le CK\,d(x,y)^\beta.
$$

先固定 $B$，再选 $0<\beta<1$ 和 $C\ge0$，最后才指定 $h,u,f,K$。[从预解式得到 Hölder 界](Holder.lean)的关键是同时控制近似误差和近似函数的振荡。`UniformResolvent.traceEstimate` 取 $\beta=\alpha\eta$。

## 高维局部估计

[局部屏障](Spatial.lean)直接使用[已证的点延拓估计](../Kahler/Dbar/ChartPointExtension.lean)。在欧氏体积的 $a$ 倍下，直径上界 $D>0$ 给出的常数为 $aD^{2n}(16\pi)^n$。选择域、权和延拓点之前就能固定这个常数。带矩阵权的 $\bar\partial$ 估计仍是独立前提，见[基础库对照](../PCF/Dependencies.md)。

## 选择入口

| 已有数据 | 入口 |
| --- | --- |
| 同一 Kähler 类中的光滑度量族和所需几何估计 | [SmoothFamily](SmoothFamily.lean) 按维数选用[高维空间估计](Spatial.lean)或[曲面嵌入](SurfaceEmbedding.lean) |
| 度量族上的迹界、振荡衰减和移位方程解算子 | [ShiftedCover](ShiftedCover.lean) · [Cover](Cover.lean) · [Testing](Testing.lean) |
| 右端具有迹控制，已知统一预解式估计 | [Trace](Trace.lean) |
| 经过密度加权的泊松方程，右端逐点有界 | [PoissonSmoothing](PoissonSmoothing.lean) |

[独立导入测试](../scripts/CheckLCMA.lean)只导入 `LCMA`。[压力方程的应用](../PCF/Continuation/PressureModulus.lean)在 PCF 一侧处理背景均值与移动均值的差别。

## 一般源项与弱解

[归一化弱解](SourceError.lean)要求逐图 $W^{1,2}$、背景均值为零、右端在移动体积下可积，并在测试函数上满足方程。以下原始估计从给定弱解出发，另有上文的源项可解性定理。下面各入口对度量族使用同一组常数，先固定 $0<\lambda\le\rho\le\Lambda$，再选择度量、右端、分解和尺度。

| 要验证的结论 | 入口和假设 |
| --- | --- |
| 命题 5.9 | [ChartResolvent.distanceCriterion](DistanceCriterion.lean) 证明迹势、全体连续函数的模、所有距离函数的测试三者等价。一般版允许不同上同调类，输入为各切片的移位预解式。 |
| 推论 1.8(i) | [boundedPower](BoundedPower.lean) 对有界相对 PSH 势给出本质上界。[continuousPower](PowerCorollaries.lean) 在同一个连续代表上给出上界、连续模及指数 $\alpha\eta\gamma/2$ 的 Hölder 估计。 |
| 推论 1.8(ii) | [conditionA](ConditionA.lean) 对 $F=|r|^n/\|r\|_n^n$ 使用共同容量控制。$0<\|r\|_n$ 是归一化的前提。由概率体积换至总质量 $V$ 的外幂体积时，参数变为 $VA/2^n$ 和 $h(2y)$。 |
| Claim 5.12 | [truncation](PowerCorollaries.lean) 允许每个尺度重选辅助势与余项。常数为 $\max(\Lambda,T,cT,c)$，其中 $c=\Lambda^{1/n}/n$。用 $t A(t)\to0$ 和 $B(t)(1+\operatorname{osc}\psi_t)\to0$ 推出连续代表。 |
| §5.3.5 | [square_example](MixedExample.lean) 在每个复维 $n\ge2$ 构造周期为 $8,8i$ 的椭圆曲线的乘积。相对 PSH 势为 Lipschitz，混合密度为 $n+f$，但 $f\in L^1\setminus L^n$。任何有限测度都不能在允许的分解中支配余项的 $n$ 次幂。 |
| 命题 5.24 | [proposition_5_24](LogTorus.lean) 在实维 $2n$ 的平坦紧商上验证中心化、弱导数和弱方程。$m=n-1$ 时解本质无界，$m>n-1$ 时对每个 $\gamma>(m-n+1)/n$，$\log(e/d)^\gamma\Omega_u(d)$ 在 $d\downarrow0$ 时趋于正无穷。 |

### 不连续有界势的顶次幂

[递减正则化](BoundedRegularization.lean)使用正斜率 Monge–Ampère 方程。[唯一概率顶次幂](BoundedMeasure.lean)由所有光滑递减逼近的共同弱极限定义。给定下降到同一函数的两列势，固定两个高于这两列的端点，使其差为测试函数的一个正倍数。在同一起点比较两条线段的能量差商，未知的起点平均值消去。单条线段的误差上界为 $M(1-(1-t)^n)$，其中 $M$ 控制端点与起点之差。先在固定 $t$ 取能量极限，再令 $t$ 趋于零。高维的 Dinew 比较只用于从顶次幂支配推出混合支配。

## 线性化超势

[光滑测试势](SuperTest.lean)满足背景均值为零及 $1+L_\omega v\ge0$。[光滑概率密度的对应](SuperTest.lean)与[预解式配对](SuperPair.lean)给出 [命题 5.27](SuperPotential.lean) 的两条恒等式和比较

$$
E_f(t)\le D_f(2t)\le4E_f(t)\qquad(t>0).
$$

上确界和误差取扩展非负实数值，因此结论也适用于无界解。对于 $L^1$ 距离，[推论 5.29](SuperCriterion.lean)区分有界性、一致连续性和某个正指数的 Hölder 连续性。正向指数为 $\beta\eta/2$，反向为 $\alpha\sigma$。

若要指定 $0<\gamma\le1$，改用[式 (5.49) 的对偶距离](PrescribedExponent.lean)。每个 $K\ge0$ 对解的 Hölder 半范数和超势的 Lipschitz 常数同时有效或同时无效。取下确界给出最佳常数相等。反向证明用[概率平均值恢复代表](HolderRecovery.lean)，不要求事先知道 $u$ 连续。

[全族入口](SuperEstimates.lean)沿用原来的体积比范围和全部估计常数。光滑测试势的满射性需要单个椭圆方程的光滑内点正则性，[坐标化证明](SmoothElliptic.lean)将其归结为欧氏球定理。

在有限图册的求解器之上，[流形入口](../PCF/StaticEstimates/ManifoldSuperPotential.lean)只引入静态文献输入。可单独导入 `PCF.StaticEstimates`。
