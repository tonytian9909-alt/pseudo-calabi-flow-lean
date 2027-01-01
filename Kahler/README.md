# 共用的 Kähler 几何与分析

`Kahler` 为椭圆估计和流的证明提供同一套几何对象。每个 Lean 模块可以按需导入。此层的导入不经过 `LCMA` 或 `PCF`。

| 按问题查找 | 入口 |
| --- | --- |
| 紧复流形、Hermitian 度量与有限覆盖 | [ManifoldHermitian](ManifoldHermitian.lean) · [ManifoldKahler](ManifoldKahler.lean) · [ComplexCover](ComplexCover.lean) |
| 势函数、Monge–Ampère 测度和包络 | [MongeAmpere](MongeAmpere) · [Pluripotential](Pluripotential) |
| 协变导数与局部坐标范数 | [Covariant](Covariant) · [HolderSpaces](HolderSpaces) |
| 热方程、抛物正则性和 Sobolev 估计 | [Heat](Heat) · [Parabolic](Parabolic) · [Sobolev](Sobolev) |
| 带权 $\bar\partial$ 估计与乘积几何 | [Dbar](Dbar) · [ProductGeometry](ProductGeometry) |
| 能量、势空间的 $d_1$ 距离和模群 properness | [Energy](Energy) · [PathDistance](PathDistance) · [FormProper](FormProper.lean) |

[Levi 形式与复 Hessian 的配对](UpperClassical.lean)、[PSH 定义的转换](Pluripotential/ExtensionPSH.lean)和[点延拓](Dbar/ChartPointExtension.lean)均可单独使用。详见[基础库和接口](../PCF/Dependencies.md)。

单个定理的适用条件以对应的 Lean 类型为准。[主定理所用的外部结果](../PCF/Release.md)单列了文献位置和量词。
