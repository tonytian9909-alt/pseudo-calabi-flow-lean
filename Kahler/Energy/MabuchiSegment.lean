module

public import Kahler.SegmentEntropy
public import Kahler.SegmentScalar
public import Kahler.ScalarSymmetry
import Kahler.CoverPartition
import Mathlib.Tactic.Ring

/-! # Mabuchi energy along the affine path

Both traces are taken in the moving metric. The trace of the original
Ricci form cancels the Ricci primitive. The average scalar curvature
term is retained throughout, including for non-normalized endpoints.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential.Represents
open Set MeasureTheory

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace M]
  {a : ComplexCover ι κ M} [Fintype κ] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [Nonempty M] {u v : a.Potential} {f : M → ℝ}
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] (h : u.Represents v f)
include h

/-- The scalar pairing on a single slice, with an arbitrary constant
in place of the scalar average. -/
theorem scalar_segment_split (c t : ℝ) :
    let w := u.segment v t
    (∫ x, f x * (c - w.scalarCurvature x) ∂w.probability ν) =
      (∫ x, u.ratio w x * w.laplacian f x ∂w.probability ν) -
      (∫ x, f x * (u.frame w x).traceRicci ∂w.probability ν) +
      c * u.segmentMean ν v f t := by
  intro w
  have cf := a.continuous_test h.twice
  have int {g : M → ℝ} (cg : Continuous g) : Integrable g (w.probability ν) :=
    cg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i := int (cf.mul ((u.continuous_traceRicci w).sub (w.continuous_traceRicci w)))
  have j := int (cf.mul (u.continuous_traceRicci w))
  have e := h.segment_scalar a.cutoffs ν t
  change (∫ x, u.ratio w x * w.laplacian f x ∂w.probability ν) =
    ∫ x, f x * ((u.frame w x).traceRicci - (w.frame w x).traceRicci) ∂w.probability ν at e
  erw [e, segmentMean, ← integral_sub i j, ← integral_const_mul, ← integral_add (i.sub j)
    ((int cf).const_mul c)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [scalarCurvature, Pi.mul_apply, Pi.sub_apply]
  ring

theorem scalar_segment_continuous (c : ℝ) :
    ContinuousOn (fun t => ∫ x, f x * (c - (u.segment v t).scalarCurvature x)
      ∂(u.segment v t).probability ν) (Icc 0 1) := by
  have cf := a.continuous_test h.twice
  exact (((h.entropy_segment_continuous ν).sub
    (u.represents_self.ricci_integral_continuous a.cutoffs ν h cf)).add
      (continuousOn_const.mul (h.segmentMean_continuous a.cutoffs ν cf))).congr
        (fun t _ => h.scalar_segment_split ν c t)

/-- The velocity of the affine path t ↦ tf is f. The density here has
mass one, so the energy is in probability units. -/
theorem mabuchi_segment_integral :
    u.mabuchi ν v f = ∫ t in (0:ℝ)..1, ∫ x,
      f x * (u.meanScalar ν - (u.segment v t).scalarCurvature x)
        ∂(u.segment v t).probability ν := by
  have cf := a.continuous_test h.twice
  have ric := u.represents_self.ricci_integral_continuous a.cutoffs ν h cf
  have mean := h.segmentMean_continuous a.cutoffs ν cf
  rw [← uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)] at ric mean
  have sub := (h.entropy_segment_integrable ν).sub ric.intervalIntegrable
  rw [mabuchi, h.entropy_segment_integral ν, ricciPrimitive, aubinMabuchi,
    ← intervalIntegral.integral_sub (h.entropy_segment_integrable ν) ric.intervalIntegrable,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add sub
      (mean.intervalIntegrable.const_mul _)]
  exact intervalIntegral.integral_congr fun t _ => (h.scalar_segment_split ν _ t).symm

end Kahler.ComplexCover.Potential.Represents
