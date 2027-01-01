# 从压力或对数体积比得到梯度估计

给定对数体积比 $F$ 的界，目标是在正等待时间后控制 $F$ 的 $W^{1,p}$ 范数。两种充分条件各有一条证明路径。全时存在使用第一条。

| 假设 | 关键估计 | 结论 |
| --- | --- | --- |
| 每个时刻的压力 $P$ 都接近具有共同空间连续模的函数 | [静态压力测试](Static/Pressure.lean) · [演化中的吸收](Evolution/PressureSlice.lean) · [时间权重](Evolution/PressureTime.lean) | [压力近似分支](Evolution/PressureSobolev.lean)及[与总时长无关的版本](Evolution/Uniform.lean) |
| 在整个时空窗口上 $\lvert F\rvert$ 一致小 | [小量阈值和加权矩](Evolution/SmallF.lean) · [演化测试](Evolution/SmallTest.lean) | [小对数体积比分支](Evolution/SmallSobolev.lean) |

## 静态计算与演化计算

[Static](Static.lean)处理单个空间切片。可独立使用[压力光滑近似](Static/Approximation.lean)、[加权逆迹估计](Static/Trace.lean)和[不同度量下的梯度比较](Static/Comparison.lean)。这里没有时间导数。

[Evolution](Evolution.lean)处理移动体积、密度演化与带时间权重的积分。[局部坐标上的测试](GradientTestsOnCharts.lean)把几何量送入[加权梯度估计](WeightedGradient.lean)。[延拓模块](../Continuation/W1pToC2Alpha.lean)负责从梯度控制得到势的内点 $C^{2,\alpha}$ 界。

## 常数的选择顺序

- 压力分支先按对数体积比的上界和目标阶数选择[参数与容许误差](Evolution/PressureData.lean)。给定连续模后再选光滑尺度。[窗口上的估计常数](Evolution/PressureConstants.lean)可以依赖这个尺度。窗口平移时复用同一组常数。
- 小量分支的阈值在窗口长度和等待时间之前选取。求导时保留指数权重，先估计加权矩，再去掉权重。
- [梯度量的换算](WeightedGradient.lean)区分 $|\nabla F|$ 与 $|\nabla F|^2$。若切片上的变量已经是梯度平方，求 $p$ 阶矩时须使用 $p/2$ 次幂。
