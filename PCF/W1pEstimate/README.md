# Gradient estimates for the log volume ratio

Assume a uniform bound for the log volume ratio $F$. The goal is to bound its $W^{1,p}$ norm after a positive waiting time. The global existence proof uses pressure approximation. The estimate for small $F$ is available independently.

| Sufficient condition | Main estimates | Conclusion |
| --- | --- | --- |
| At every time, the pressure $P$ is uniformly close to a function from a family with a common spatial modulus of continuity. | [Static pressure test](Static/Pressure.lean) · [Absorption in the evolution inequality](Evolution/PressureSlice.lean) · [Time weights](Evolution/PressureTime.lean) | [Sobolev bound](Evolution/PressureSobolev.lean) and [a bound independent of total duration](Evolution/Uniform.lean) |
| $\lvert F\rvert$ is uniformly small on the entire space-time window. | [Smallness threshold and weighted moments](Evolution/SmallF.lean) · [Evolution test](Evolution/SmallTest.lean) | [Sobolev bound for small log volume ratio](Evolution/SmallSobolev.lean) |

## Spatial and evolution estimates

[Static](Static.lean) works on a single spatial slice. [Smooth approximation of the pressure](Static/Approximation.lean), the [weighted inverse trace estimate](Static/Trace.lean) and [comparison of gradients in two metrics](Static/Comparison.lean) require no time derivatives.

[Evolution](Evolution.lean) treats the moving volume, the evolution of the density and time-weighted integrals. [Tests in local coordinates](GradientTestsOnCharts.lean) supply geometric quantities to the [weighted gradient bound](WeightedGradient.lean). The [continuation argument](../Continuation/W1pToC2Alpha.lean) converts gradient control into an interior $C^{2,\alpha}$ bound for the potential.

## Order of the choices

1. **Pressure approximation.** With the background fixed, use the bound on $|F|$ and the desired Sobolev exponent to choose the [parameters and approximation tolerance](Evolution/PressureData.lean). The coefficient of the density moment precedes the absorption parameter $K$. Once the common modulus is given, choose a smoothing radius. The trace coefficient and [constants for each window](Evolution/PressureConstants.lean) may depend on that radius. The same constants apply to all translates of the window.
2. **Small log volume ratio.** Choose the smallness threshold before the length of the window or the waiting time. Keep the weight $\exp(KF^2)$ inside the moment when differentiating. Remove it only after bounding the weighted moment.
3. **Gradient powers.** The [conversion to the Sobolev norm](WeightedGradient.lean) distinguishes $|\nabla F|$ from $|\nabla F|^2$. When the variable on a slice is the squared gradient, a moment of order $p$ for the gradient uses the power $p/2$ of that variable.
