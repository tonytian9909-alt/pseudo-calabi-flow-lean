module

public import Kahler.CoverJacobianBound
public import Kahler.Energy.CoverAubinDensity
public import Kahler.Energy.CoverMabuchi

/-! # Independence of extensions outside chart domains

Two representatives of the same scalar agree on the chart sources.
The operators, volumes and energies used on the base consequently
agree even though the two structures need not be equal.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential.Represents
open MeasureTheory Set

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι]

section
variable [TopologicalSpace M] {a : ComplexCover ι κ M} {u v b : a.Potential} {φ : M → ℝ}

theorem zero_of_same (p : b.Represents u φ) (q : b.Represents v φ) : v.Represents u 0 := by
  simpa only [sub_self] using q.diff p

variable (z : v.Represents u 0) (b : a.Potential)
include z

theorem traceRicci_eq_of_zero (x : M) : (b.frame u x).traceRicci = (b.frame v x).traceRicci := by
  have hy := a.point_mem x
  rw [← a.point_eq x, b.traceRicci_chart u hy, b.traceRicci_chart v hy, z.metric_eq_of_zero hy]

theorem ratio_eq_of_zero : b.ratio u = b.ratio v := by
  funext x
  have hy := a.point_mem x
  rw [← a.point_eq x, b.ratio_log u hy, b.ratio_log v hy, z.metric_eq_of_zero hy]

theorem segment_of_zero (t : ℝ) : (b.segment v t).Represents (b.segment u t) 0 := by
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · intro i y hy
    have e : u.v i y = v.v i y := sub_eq_zero.mp (z i y hy)
    simp only [b.segment_v u ht, b.segment_v v ht, e, sub_self, Pi.zero_apply]
  · rw [b.segment_of_notMem u ht, b.segment_of_notMem v ht]
    exact b.represents_self

variable [MeasurableSpace M] [BorelSpace M] (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

theorem volume_eq_of_zero [Countable κ] : u.volume ν = v.volume ν := by
  rw [v.volume_ratio ν u, z.ratio_eq_of_zero v]
  exact (v.volume_ratio ν v).symm

variable [Fintype κ]

theorem probability_eq_of_zero : u.probability ν = v.probability ν := by
  rw [probability, probability, z.volume_eq_of_zero]

theorem aubinMabuchi_eq_of_zero (φ : M → ℝ) : b.aubinMabuchi ν u φ = b.aubinMabuchi ν v φ := by
  simp only [aubinMabuchi, segmentMean, (z.segment_of_zero b _).probability_eq_of_zero]

theorem ricciPrimitive_eq_of_zero (k : a.Potential) (φ : M → ℝ) :
    k.ricciPrimitive ν b u φ = k.ricciPrimitive ν b v φ := by
  simp only [ricciPrimitive, (z.segment_of_zero b _).probability_eq_of_zero,
    (z.segment_of_zero b _).traceRicci_eq_of_zero]

end

variable [MetricSpace M] {a : ComplexCover ι κ M} {u v : a.Potential}
  [Fintype κ] [MeasurableSpace M] [BorelSpace M] (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

theorem mabuchi_eq_of_zero (z : v.Represents u 0) (b : a.Potential) (φ : M → ℝ) :
    b.mabuchi ν u φ = b.mabuchi ν v φ := by
  simp only [mabuchi, relativeEntropy, z.ratio_eq_of_zero b, z.ricciPrimitive_eq_of_zero,
    z.aubinMabuchi_eq_of_zero]

end Kahler.ComplexCover.Potential.Represents
