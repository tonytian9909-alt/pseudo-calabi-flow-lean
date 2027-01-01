module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # The trace of a weighted flux in real coordinates

Differentiating the density contributes a rank-one map. Its trace is
the directional derivative of the density along the vector field.
-/

@[expose] public section
namespace Kahler
open LinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem trace_weighted_derivative {ρ : E → ℝ} {V : E → E} {x : E}
    (hr : DifferentiableAt ℝ ρ x) (hv : DifferentiableAt ℝ V x) :
    trace ℝ E (fderiv ℝ (fun y => ρ y • V y) x).toLinearMap =
      ρ x * trace ℝ E (fderiv ℝ V x).toLinearMap + fderiv ℝ ρ x (V x) := by
  rw [fderiv_fun_smul hr hv]
  change trace ℝ E (ρ x • (fderiv ℝ V x).toLinearMap +
    (fderiv ℝ ρ x).toLinearMap.smulRight (V x)) = _
  rw [map_add, map_smul, smul_eq_mul, trace_smulRight]
  rfl

/-- It suffices to know the trace of the correction to the ordinary
derivative of a vector field. -/
theorem weighted_divergence_eq_trace {V : E → E} {ρ : E → ℝ} {x : E} {L : E →L[ℝ] E}
    (hr : DifferentiableAt ℝ ρ x) (hp : 0 < ρ x) (hv : DifferentiableAt ℝ V x)
    (h : fderiv ℝ ρ x (V x) = ρ x * trace ℝ E (L - fderiv ℝ V x).toLinearMap) :
    trace ℝ E (fderiv ℝ (fun y => ρ y • V y) x).toLinearMap / ρ x =
      trace ℝ E L.toLinearMap := by
  rw [trace_weighted_derivative hr hv, h, ContinuousLinearMap.toLinearMap_sub, map_sub,
    ← mul_add, add_sub_cancel, mul_div_cancel_left₀ _ hp.ne']

end Kahler
