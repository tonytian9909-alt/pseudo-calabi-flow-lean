module

public import Kahler.MetricGradient
public import Mathlib.LinearAlgebra.Trace

/-! # Divergence form of a scalar Laplacian in real coordinates

For a positive metric B and a positive density ρ the flux is ρ times
the metric gradient. Choosing the square root of the Gram determinant
for ρ gives the Laplace–Beltrami operator.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (B : E → E →L[ℝ] E →L[ℝ] ℝ) (ρ : E → ℝ) (f : E → ℝ)

def metricFlux (x : E) : E :=
  ρ x • metricGradient (B x) (fderiv ℝ f x)

def coordinateLaplacian [FiniteDimensional ℝ E] (x : E) : ℝ :=
  LinearMap.trace ℝ E (fderiv ℝ (metricFlux B ρ f) x).toLinearMap / ρ x

theorem coordinateLaplacian_congr [FiniteDimensional ℝ E]
    {B' : E → E →L[ℝ] E →L[ℝ] ℝ} {ρ' f' : E → ℝ} {x : E}
    (hb : B =ᶠ[𝓝 x] B') (hr : ρ =ᶠ[𝓝 x] ρ') (hf : f =ᶠ[𝓝 x] f') :
    coordinateLaplacian B ρ f x = coordinateLaplacian B' ρ' f' x := by
  have eq : metricFlux B ρ f =ᶠ[𝓝 x] metricFlux B' ρ' f' := by
    filter_upwards [hb, hr, hf.eventuallyEq_nhds] with y eb er ed
    rw [metricFlux, metricFlux, eb, er, ed.fderiv_eq]
  rw [coordinateLaplacian, coordinateLaplacian, eq.fderiv_eq, hr.eq_of_nhds]

end Kahler
