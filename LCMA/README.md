# 线性化复 Monge–Ampère 方程的 Hölder 估计

这里研究一族椭圆方程。指标 $h$ 可以是任意参数，定理不要求时间导数、演化方程或某个流的解。单独构建可运行 `lake --wfail build LCMA`。

```lean
import LCMA

#check LCMA.SmoothClass.estimates
#check LCMA.CoverEstimates.of_smooth
#check LCMA.UniformResolvent.traceEstimate
#check LCMA.UniformDecay.poissonHolder
```

## 由迹控制源项

[Family 和 TraceEstimate](Trace.lean)固定对数体积比 $F_h$、逆迹 $T_h=\operatorname{tr}_{\omega_h}\omega_0$、背景均值和求解关系。在几何实现中，若 $|F_h|\le B$、$\Delta_h u=f$、$u$ 的背景均值为零且 $|f|\le K T_h$，则目标是

$$
\|u\|_\infty\le CK,\qquad |u(x)-u(y)|\le CK\,d(x,y)^\beta.
$$

先固定 $B$，再选 $0<\beta<1$ 和 $C\ge0$，最后才指定 $h,u,f,K$。[从预解式得到 Hölder 界](Holder.lean)的关键是同时控制近似误差和近似函数的振荡。`UniformResolvent.traceEstimate` 取 $\beta=\alpha\eta$。

## 选择入口

| 已有数据 | 入口 |
| --- | --- |
| 同一 Kähler 类中的光滑度量族和所需几何估计 | [SmoothFamily](SmoothFamily.lean) 按维数选用[高维空间估计](Spatial.lean)或[曲面嵌入](SurfaceEmbedding.lean) |
| 度量族上的迹界、振荡衰减和移位方程解算子 | [ShiftedCover](ShiftedCover.lean) · [Cover](Cover.lean) · [Testing](Testing.lean) |
| 右端具有迹控制，已知统一预解式估计 | [Trace](Trace.lean) |
| 经过密度加权的泊松方程，右端逐点有界 | [PoissonSmoothing](PoissonSmoothing.lean) |

[独立导入测试](../scripts/CheckLCMA.lean)只导入 `LCMA`。[压力方程的应用](../PCF/Continuation/PressureModulus.lean)在 PCF 一侧处理背景均值与移动均值的差别。
