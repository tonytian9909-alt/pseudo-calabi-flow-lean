module

public import Kahler.IntrinsicRicci
public import Kahler.KahlerRicci
public import Kahler.CoverRicci
public import Kahler.CoverHessianTrace
import Mathlib.Tactic.NormNum

/-! # The Ricci form and the Ricci contraction on a complex cover

Use the same real atlas and tangent inner products as for the heat
operator. Only the basic C⁴ regularity of the potentials is used.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Bundle Filter MatrixCalculus ComplexHessian ComplexCoordinates
open PotentialChart (complexify)
open scoped Manifold ContDiff Topology

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (k : a.Potential)

local notation "E" => (ι → ℂ)
local notation "J" => 𝓘(ℝ, E)

/-- Ricci curvature evaluated on the tangent vectors with given chart components. -/
def realRicci (x : M) (v w : E) : ℝ :=
  letI := a.realAtlas
  letI := a.realAtlas_manifold_of_le (show 2 ≤ (4 : ℕ∞ω) by norm_num)
  letI := k.tangentMetric
  letI : IsContMDiffRiemannianBundle J 2 E (fun y : M => TangentSpace J y) := k.metricRegular_two
  manifoldRicci J x ((tangentSpaceCastModel J x).symm v) ((tangentSpaceCastModel J x).symm w)

theorem realRicci_eq (x : M) (v w : E) :
    k.realRicci x v w =
      ricciContraction (christoffel (k.pullbackMetric (a.index x))) (a.point x) v w := by
  let := a.realAtlas
  let := a.realAtlas_manifold_of_le (show 2 ≤ (4 : ℕ∞ω) by norm_num)
  let := k.tangentMetric
  let _ : IsContMDiffRiemannianBundle J 2 E (fun y : M => TangentSpace J y) := k.metricRegular_two
  have eq := manifoldRicci_eq J x ((tangentSpaceCastModel J x).symm v)
    ((tangentSpaceCastModel J x).symm w)
  rw [k.chartForm_eq, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply] at eq
  exact eq

theorem ricciContraction_pullback {i : κ} {z : ι → ℂ} (hz : z ∈ (a.e i).source) (v w : E) :
    ricciContraction (christoffel (k.pullbackMetric i)) z v w =
      realMetricForm (k.chartRicci i z) v w := by
  have near := (a.e i).open_source.eventually_mem hz
  have hp := near.mono fun _ h => k.positive i _ h
  have hf := (k.smooth i).contDiffAt ((a.e i).open_source.mem_nhds hz)
  have eq : k.pullbackMetric i =ᶠ[𝓝 z] fun y => realMetricForm (k.metric i y) :=
    near.mono fun _ h => k.pullbackMetric_eq h
  have lg : logDet (k.metric i) =ᶠ[𝓝 z]
      complexify (fun y => Real.log (k.metric i y).det.re) :=
    near.mono fun _ h => k.logDet_real h
  rw [ricciContraction_congr v w (eq.eventuallyEq_nhds.mono fun _ h => christoffel_congr h),
    chartRicci, gram_congr X Y lg]
  exact ricciContraction_hessian hf hp v w

theorem realRicci_chart (x : M) (v w : E) :
    k.realRicci x v w = realMetricForm (k.chartRicci (a.index x) (a.point x)) v w :=
  (k.realRicci_eq x v w).trans (k.ricciContraction_pullback (a.point_mem x) v w)

end Kahler.ComplexCover.Potential
