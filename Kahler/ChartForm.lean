module

public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-! # Real metric in extended coordinates

The parametrization and the two tangent slots use the same chart.
Only the values on the chart target will be used.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Bundle Filter Set Manifold
open scoped Manifold Topology RealInnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [g : RiemannianBundle (fun x : M => TangentSpace I x)]

def chartForm (x : M) (z : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  let e := (extChartAt I x).symm
  let D := (mfderiv 𝓘(ℝ,E) I e z).comp (tangentSpaceCastModel 𝓘(ℝ,E) z).symm.toContinuousLinearMap
  (g.g.inner (e z)).bilinearComp D D

end Kahler
