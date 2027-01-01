module

public import Kahler.ScalarSymmetry
public import Kahler.CoverShift

/-! # Spatially constant shifts preserve the Hessian and scalar curvature -/
@[expose] public section
namespace Kahler.ComplexCover
open ComplexHessian ComplexCoordinates
variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M}

theorem hessian_sub_const (a : ComplexCover ι κ M) (f : M → ℝ) (c : ℝ) :
    a.hessian (fun x => f x - c) = a.hessian f :=
  funext fun i => gram_complexify_sub_const X Y (f ∘ a.e i) c

theorem Potential.shift_scalarCurvature (b : a.Potential) (d : ℝ) (x : M) :
    (b.shift d).scalarCurvature x = b.scalarCurvature x := by
  have hy := a.point_mem x
  rw [scalarCurvature, scalarCurvature, ← a.point_eq x, (b.shift d).traceRicci_chart _ hy,
    b.traceRicci_chart _ hy, chartRicci, chartRicci, shift_metric]

end Kahler.ComplexCover
