module

public import Kahler.CoverRicciChange

/-! # The Ricci correction in the first variation of entropy

The Laplacian and the trace both use the moving metric. Only the first
Ricci tensor in the difference comes from the reference metric.
-/

@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace M]
  {a : ComplexCover ι κ M} [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (p : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] {f : M → ℝ}

include p

/-- Green symmetry transfers the Laplacian to the logarithmic volume ratio.
The two metrics need not belong to the same Kähler class. -/
theorem integral_ratio_laplacian (u w : a.Potential) (hf : a.Twice f) :
    (∫ x, u.ratio w x * w.laplacian f x ∂w.probability ν) =
      ∫ x, f x * ((u.frame w x).traceRicci - (w.frame w x).traceRicci) ∂w.probability ν := by
  simp_rw [u.traceRicci_change w w, sub_sub_cancel]
  exact neg_injective (w.pairing_comm p ν (u.smooth_ratio w) hf)

/-- At each point of a potential segment, its direction is already a valid Green test. -/
theorem Represents.segment_scalar {u v : a.Potential} (h : u.Represents v f) (t : ℝ) :
    let w := u.segment v t
    (∫ x, u.ratio w x * w.laplacian f x ∂w.probability ν) =
      ∫ x, f x * ((u.frame w x).traceRicci - (w.frame w x).traceRicci) ∂w.probability ν :=
  integral_ratio_laplacian p ν u _ h.twice

end Kahler.ComplexCover.Potential
