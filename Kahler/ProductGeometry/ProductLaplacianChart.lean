module

public import Kahler.ProductGeometry.ProductSubharmonic

/-! # Chart independence for local product tests

The divergence formula for the scaled product metric holds in every
chart at a point of the test set, even for a nonseparable test function.
-/

@[expose] public section
namespace Kahler.ComplexCover.Potential

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (k : a.Potential) {l : ℝ} {V : M × ℝ → ℝ}
  {S : Set (M × ℝ)} {i : κ} {y : ι → ℂ} {s : ℝ}

theorem productLaplacian_chart (hl : 0 < l) (reg : a.TwiceProductOn S V)
    (hi : y ∈ (a.e i).source) (hs : (a.e i y,s) ∈ S) :
    k.productLaplacian l V (a.e i y,s) =
      coordinateLaplacian (fun z : (ι → ℂ) × ℝ => productMetricForm l (k.pullbackMetric i z.1))
        (k.realProductDensity l i) (fun z => V (a.e i z.1,z.2)) (y,s) := by
  have h := reg _ _ s (a.point_mem (a.e i y)) (by rwa [a.point_eq])
  exact (k.productLaplacian_eq (V := V) (p := (a.e i y,s)) hl h).trans
    (k.productCoordinateLaplacian_eq (V := V) hl hi (reg i y s hi hs)).symm

end Kahler.ComplexCover.Potential
