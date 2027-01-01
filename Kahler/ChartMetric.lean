module

public import Kahler.ChartLinked
public import Kahler.ChainMetric
public import Kahler.ChartSpeedBound
import Kahler.ChainBound
import Kahler.TestDensity
import Kahler.RealAtlas
import Mathlib.Topology.Metrizable.Urysohn

/-! # The metric defined by a positive chart potential

Compactness and local coordinate charts give a countable basis. An
auxiliary compatible metric is used only to obtain separating tests.
Their real differential bounds imply separation by the chain distance,
which then gives a metric with the original topology.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Set TopologicalSpace

variable {ι κ X : Type*} [Fintype ι] [TopologicalSpace X] {a : ComplexCover ι κ X}

/-- Compactness suffices even when the atlas is not countable. -/
theorem secondCountable [CompactSpace X] (a : ComplexCover ι κ X) :
    SecondCountableTopology X := by
  let := a.realAtlas
  exact ChartedSpace.secondCountable_of_sigmaCompact (ι → ℂ) X

namespace Potential
variable [DecidableEq ι] (k : a.Potential)

/-- A gradient estimate gives a two-point estimate without selecting
a shortest path. The √2 converts the complex to the real gradient. -/
theorem test_distance_bound (link : Chain.Linked k.step) {f : X → ℝ} {L : ℝ}
    (hf : a.Twice f) (hl : 0 ≤ L) (bound : ∀ x, Real.sqrt 2 * k.length f x ≤ L)
    (x y : X) : |f x - f y| ≤ L * Chain.distance k.step x y := by
  rw [← Real.dist_eq]
  refine Chain.distance_map_le link hl ?_ x y
  intro u v r hr e
  rw [Real.dist_eq]
  exact k.step_bound hf hl bound hr e

variable [CompactSpace X] [T2Space X]

theorem eq_of_stepDistance_eq_zero (link : Chain.Linked k.step) (x y : X)
    (h : Chain.distance k.step x y = 0) : x = y := by
  have := a.secondCountable
  let : MetricSpace X := metrizableSpaceMetric X
  by_contra ne
  obtain ⟨_,⟨f,hf,rfl⟩,diff⟩ := a.test4_separates ne
  change (f : X → ℝ) ∈ a.Test4 at hf
  have twice : a.Twice f := fun i => (hf i).of_le (by norm_num)
  have ct := k.continuous_length (f := f) (fun i => (twice i).of_le (by norm_num))
  obtain ⟨C,cap⟩ := isCompact_univ.bddAbove_image (ct.const_mul (Real.sqrt 2)).continuousOn
  have le (z : X) : Real.sqrt 2 * k.length f z ≤ C := cap (mem_image_of_mem _ (mem_univ z))
  have hc := (mul_nonneg (Real.sqrt_nonneg 2) (k.length_nonneg f x)).trans (le x)
  have b := k.test_distance_bound link twice hc le x y
  rw [h,mul_zero] at b
  exact diff (sub_eq_zero.mp (abs_nonpos_iff.mp b))

/-- Use locally via `letI := k.chartMetric`. The cover, compactness
and Borel structure remain those of the original space. -/
@[instance_reducible]
def chartMetric [PreconnectedSpace X] : MetricSpace X := by
  haveI := a.secondCountable
  letI : MetricSpace X := metrizableSpaceMetric X
  exact Chain.metricSpace k.linked (k.continuous_chartDistance k.linked)
    (k.eq_of_stepDistance_eq_zero k.linked)

theorem chartMetric_background [PreconnectedSpace X] :
    letI := k.chartMetric
    k.BackgroundDistance :=
  k.linked.isGLB

end Potential
end Kahler.ComplexCover
