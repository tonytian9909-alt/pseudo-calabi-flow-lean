module

public import Kahler.RechartGeometry
public import Kahler.RechartVolume
public import Kahler.Energy.CoverMabuchi

/-! # Intrinsic normalizations and energies on a refined cover

The straight segment and the subtraction of a constant commute with
reparametrization. Thus a gauge fixed by the Aubin–Mabuchi primitive
needs no readjustment when passing to unit ball charts.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Rechart
open Set MeasureTheory

variable {ι κ M J : Type*} [Fintype ι] [DecidableEq ι]

section
variable [TopologicalSpace M] {a : ComplexCover ι κ M}
  (r : a.Rechart J) (b u v : a.Potential)

theorem shift (c : ℝ) : r.pull (b.shift c) = (r.pull b).shift c := rfl

theorem segment (t : ℝ) : r.pull (b.segment u t) = (r.pull b).segment (r.pull u) t := by
  by_cases h : t ∈ Icc (0 : ℝ) 1
  · rw [Potential.segment, Potential.segment, dite_eq_left h, dite_eq_left h]
    rfl
  · rw [b.segment_of_notMem u h, (r.pull b).segment_of_notMem (r.pull u) h]

variable [Fintype κ] [Fintype J] [MeasurableSpace M] [BorelSpace M]
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] (φ : M → ℝ)

theorem segmentMean :
    (r.pull b).segmentMean ν (r.pull u) φ = b.segmentMean ν u φ := by
  funext t
  simp only [Potential.segmentMean, ← r.segment, r.probability]

theorem aubinMabuchi :
    (r.pull b).aubinMabuchi ν (r.pull u) φ = b.aubinMabuchi ν u φ := by
  simp only [Potential.aubinMabuchi, r.segmentMean]

theorem ricciPrimitive :
    (r.pull b).ricciPrimitive ν (r.pull u) (r.pull v) φ = b.ricciPrimitive ν u v φ := by
  simp only [Potential.ricciPrimitive, ← r.segment, r.probability, r.traceRicci]

end

variable [MetricSpace M] {a : ComplexCover ι κ M} (r : a.Rechart J) (b u : a.Potential)
  [Fintype κ] [Fintype J] [MeasurableSpace M] [BorelSpace M]
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

theorem meanScalar : (r.pull b).meanScalar ν = b.meanScalar ν := by
  simp only [Potential.meanScalar, r.traceRicci, r.probability]

theorem relativeEntropy : (r.pull b).relativeEntropy ν (r.pull u) = b.relativeEntropy ν u := by
  simp only [Potential.relativeEntropy, r.ratio, r.probability]

theorem mabuchi (φ : M → ℝ) : (r.pull b).mabuchi ν (r.pull u) φ = b.mabuchi ν u φ := by
  rw [Potential.mabuchi, r.relativeEntropy, r.ricciPrimitive, r.meanScalar, r.aubinMabuchi]
  rfl

end Kahler.ComplexCover.Rechart
