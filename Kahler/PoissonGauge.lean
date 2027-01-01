module

public import Kahler.PoissonTest
public import Kahler.SmoothStep
import Kahler.CoverJacobianBound
import Kahler.CoverShift

/-! # Passing from an arbitrary gauge to a fixed-metric Poisson test

The additive normalization can change on every slice. Only the
Laplacian and the ratio of the volume forms enter the equation.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory MatrixCalculus

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} {b g u : a.Potential} {φ : X → ℝ}

theorem Represents.smoothScalar (h : b.Represents g φ) (hb : b.Smooth) (hg : g.Smooth) :
    a.SmoothScalar φ :=
  fun i => ((hg i).sub (hb i)).congr (fun _ hy => (h i _ hy).symm)

variable [Fintype κ] [MeasurableSpace X] [BorelSpace X]
  {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]

/-- The solution transfers along a spatially constant difference of
potentials, irrespective of their extensions outside chart sources. -/
theorem PoissonTests.of_shift {c : ℝ} (sol : b.PoissonTests u ν)
    (h : (g.shift c).Represents u 0) : b.PoissonTests g ν := by
  intro f zero
  obtain ⟨y,eq⟩ := sol f zero
  have ratio : b.ratio u = b.ratio (g.shift c) := by
    funext x
    simp only [Potential.ratio, logDet, h.metric_eq_of_zero (a.point_mem x)]
  rw [ratio, shift_ratio, h.laplacian_eq_of_zero, shift_laplacian_op] at eq
  exact ⟨y,eq⟩

end Kahler.ComplexCover.Potential
