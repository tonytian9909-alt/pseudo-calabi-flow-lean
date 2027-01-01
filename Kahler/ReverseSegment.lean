module

public import Kahler.PoissonTest
import Mathlib.Algebra.Order.Interval.Set.Instances

/-! # Reversing an affine segment of potentials

Reversal preserves the chart potentials themselves on the closed unit
interval. Outside the interval each segment uses its own first endpoint.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X}

theorem segment_reverse (k u : a.Potential) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    u.segment k t = k.segment u (1 - t) := by
  apply eq_of_v
  funext i
  rw [u.segment_v k ht, k.segment_v u (Icc.one_sub_mem ht), sub_sub_cancel]
  exact funext fun _ => add_comm _ _

/-- Both directions use the same background probability and the same
Poisson solutions. No continuity of the chosen solutions is required. -/
theorem reverse_poisson [Fintype κ] [MeasurableSpace X] [BorelSpace X]
    {b k u : a.Potential} {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]
    (sol : ∀ t ∈ Icc (0 : ℝ) 1, b.PoissonTests (k.segment u t) ν) :
    ∀ t ∈ Icc (0 : ℝ) 1, b.PoissonTests (u.segment k t) ν := by
  intro t ht
  rw [segment_reverse k u t ht]
  exact sol _ (Icc.one_sub_mem ht)

end Kahler.ComplexCover.Potential
