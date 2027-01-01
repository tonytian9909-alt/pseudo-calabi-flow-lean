# Pseudo-Calabi flow in Lean 4

On a compact connected Kähler manifold of positive complex dimension, the pseudo-Calabi flow from a smooth metric in the given class exists for all time. Under properness of the Mabuchi energy modulo automorphisms and the stated comparison theorems, the same flow converges exponentially to a cscK metric in the original coordinates. Lean checks these conclusions **conditional on the explicit literature hypotheses** in the [theorem statement and references](PCF/Release.md).

[Read the paper](paper/Formalization-of-Pseudo-Calabi-Flow-in-Lean.pdf) · [LaTeX](paper/main.tex) · [arXiv source](paper/PCF-arXiv-source.tar.gz) · [Flow proof](PCF/README.md) · [Independent LCMA library](LCMA/README.md)

## Verify the project

With [elan](https://github.com/leanprover/elan), Git and a POSIX shell installed, run this from the repository root.

```sh
sh scripts/verify.sh
```

The first run needs network access and disk space for Lean and the locked dependencies. The script checks file hashes, builds the libraries with warnings as errors, checks the statements and proof dependencies, audits axioms, and replays selected modules. For a full replay of the three entry points and all their imports from an empty kernel, use `sh scripts/verify.sh --fresh`. This takes considerably more time and memory. To build just the elliptic theory, use `lake --wfail build LCMA`.

The [expanded statement](scripts/CheckPCFStatement.lean) checks the metric equation, the unique normalized pressure and the quantifiers of the rate. A single $\delta>0$ works for every derivative order $k$, with a separate $C_k$ for each order. The [audit](scripts/MainAudit.lean) checks that the existence proof uses the [LCMA trace estimate](LCMA/Trace.lean) and does not use properness. The [optional solver build](scripts/solver/README.md) discharges the positive-slope Monge–Ampère input in a separate dependency environment.

## 主定理

[主定理](PCF/Flow/ManifoldTheorems.lean)把两个结论写在同一个 Lean 命题里。先构造唯一的全时光滑度量流，再对**同一条流**加入收敛条件。两部分都使用[显式列出的外部定理](PCF/Release.md)，其中 properness 只用于收敛。

[基础库和接口](PCF/Dependencies.md)列出直接复用的 Lean 结果及仍需外引的定理。LCMA 的带权 $L^2$ 点延拓已由 [Ohsawa–Takegoshi 延拓库](https://github.com/callitanything/l2-extension-lean/tree/47deb42832d3d83cd31797814ad262438bfa878f)推出。高维入口无需再传入点延拓假设。

[独立陈述检查](scripts/CheckPaper.lean)固定主定理及各阶指数收敛的量词顺序。[正斜率方程接口](PCF/Dependencies.md#正斜率方程的兼容性检查)比较实二形式和复矩阵的表述。[独立求解器构建](scripts/solver/README.md)实际调用上游存在定理并证明 `YauEquation`。默认构建保留这项显式前提，以分开两套 TauCeti 依赖。

## 证明路线

令 $F=\log(\omega_\varphi^n/\omega_0^n)$，$P$ 为移动体积下均值为零的压力。延拓的关键是从 $F$ 的界得到 $P$ 的共同空间连续模，再把它转化为势的正则性。

```mermaid
flowchart TD
    A["初始度量与势的规范"] --> B["短时解与唯一性"]
    B --> C["密度矩与 C⁰ 估计"]
    C --> D["LCMA 给出压力的 Hölder 估计"]
    D --> E["F 的 W¹ᵖ 估计"]
    E --> F["势的 C²ᵅ 估计"]
    F --> G["统一重启与长时间存在"]
    F --> H["正时间高阶估计"]
    G --> I["同一条全时解上的正则时间窗"]
    H --> I
    P["模自同构群 properness"] --> I
    I --> J["能量耗散与 cscK 聚点"]
    J --> K["局部稳定性与指数收敛"]
```

| 想了解的步骤 | Lean 入口 |
| --- | --- |
| 方程、压力和势的规范 | [Equation](PCF/Equation) |
| 线性化算子的逆估计与局部解 | [Linearization](PCF/Linearization) · [ShortTime](PCF/ShortTime) |
| 零阶估计与独立的线性化复 Monge–Ampère 估计 | [C0Estimate](PCF/C0Estimate) · [LCMA](LCMA) |
| 梯度估计与有限时间延拓 | [W1pEstimate](PCF/W1pEstimate) · [Continuation](PCF/Continuation) |
| 统一高阶估计、轨道控制与能量耗散 | [CkAlphaEstimate](PCF/CkAlphaEstimate) · [Properness](PCF/Properness) · [Dissipation](PCF/Dissipation) |
| 稳定性与原坐标下的收敛 | [Stability](PCF/Stability) · [Convergence](PCF/Convergence) |
| 从流形数据得到主定理 | [Flow](PCF/Flow) · [逐步阅读指南](PCF/README.md) |

[Kahler](Kahler) 提供共用的几何分析工具。[LCMA](LCMA/README.md) 只依赖共用工具和基础库，可在独立的椭圆问题中使用。

## 投影与稳定性

[轨道投影](PCF/Projection.lean)是独立入口。在给定 cscK 背景上，它选取唯一的最近势，再选取实现它的自同构。参见[投影证明与三项测地线外引](PCF/Stability/Projection/README.md)。主定理采用固定坐标下的稳定性，未引入这三项假设。下方命令还检查[普通 Hölder 初值、体积矩和接触集](PCF/README.md#初值正则性密度矩和接触集)与[独立静态估计](PCF/StaticEstimates.lean)。

## 检查定理

```lean
import PCF.Main
import PCF.Projection
import PCF.Applications
import PCF.StaticEstimates

#check PCF.Flow.manifold_global_and_limit
#check PCF.Flow.manifold_curve_global_and_limit
#check PCF.Flow.manifold_higher_global_and_limit
#check PCF.Flow.manifold_curve_of_volume
#check PCF.Flow.manifold_higher_of_volume
#check PCF.Flow.manifold_classical_flow
#check PCF.Flow.manifold_volume_form
#check PCF.Flow.manifold_window_moments
#check PCF.Flow.manifold_lcma_sources
#check PCF.Flow.manifold_lcma_superpotential
#check PCF.Flow.manifoldProjection
#check PCF.Flow.manifold_projection_retraction
#check PCF.Flow.manifold_projection_window
#print axioms PCF.Flow.manifold_global_and_limit
```

首次安装 [elan](https://github.com/leanprover/elan) 后，在仓库根目录运行 `sh scripts/verify.sh`。脚本先校验发布文件，再获取所需缓存并运行 Lean。修改源码后，可以运行 `sh scripts/check-main.sh` 跳过文件校验。使用 `--fresh` 可从空内核环境重放 PCF、投影及 LCMA 和它们的全部依赖。

[主线审计](scripts/MainAudit.lean)检查定理参数顺序、证明依赖和允许的公理。[范围与外部前提](PCF/Release.md)列出不同维数所需的分析结果及其来源。
