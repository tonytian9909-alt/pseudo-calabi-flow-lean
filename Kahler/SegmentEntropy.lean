module

public import Kahler.Energy.CoverMabuchi
public import Kahler.SegmentOperator
import Kahler.CoverPartition
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-! # First variation of relative entropy along a Kähler segment

Jacobi's formula differentiates the density on the fixed probability
space. Moving the result back to the varying probability space removes
the extra Laplacian term by Stokes. Only the interior derivative is
needed, and the weighted operator is continuous up to both endpoints.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set MeasureTheory

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace M]
  {a : ComplexCover ι κ M} {u v : a.Potential} {f : M → ℝ}

theorem continuous_ratio_segment (u v : a.Potential) :
    ContinuousOn (fun z : ℝ × M => u.ratio (u.segment v z.1) z.2) (Icc 0 1 ×ˢ univ) := by
  have c := (u.exp_ratio_segment u v).log (fun _ _ => (Real.exp_pos _).ne')
  exact c.congr fun z _ => (Real.log_exp _).symm

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

theorem continuous_entropy_segment (u v : a.Potential) :
    ContinuousOn (fun t => u.relativeEntropy ν (u.segment v t)) (Icc 0 1) :=
  continuousOn_integral_of_compact_support (μ := u.probability ν) isCompact_univ
    ((u.exp_ratio_segment u v).mul (u.continuous_ratio_segment v))
    (fun _ _ _ hx => absurd (mem_univ _) hx)

namespace Represents
variable (h : u.Represents v f)
include h

theorem entropy_segment_continuous :
    ContinuousOn (fun t : ℝ => ∫ x, u.ratio (u.segment v t) x * (u.segment v t).laplacian f x
      ∂(u.segment v t).probability ν) (Icc 0 1) := by
  let g := fun t x => u.ratio (u.segment v t) x *
    (u.segmentDensity v t x * (u.segment v t).laplacian f x)
  have cg : ContinuousOn (Function.uncurry g) (Icc 0 1 ×ˢ univ) :=
    (u.continuous_ratio_segment v).mul (u.continuous_segment_operator u v h.twice)
  refine (continuousOn_integral_of_compact_support (μ := u.probability ν) isCompact_univ
    cg (fun _ _ _ hx => absurd (mem_univ _) hx)).congr ?_
  intro t ht
  dsimp only
  rw [(h.segment ht).probability_ratio a.cutoffs ν, integral_exp_density (u.continuous_ratio _)]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_left_comm _ _ _)

theorem entropy_segment_integrable :
    IntervalIntegrable (fun t : ℝ => ∫ x, u.ratio (u.segment v t) x * (u.segment v t).laplacian f x
      ∂(u.segment v t).probability ν) MeasureTheory.volume 0 1 := by
  have c := h.entropy_segment_continuous ν
  rw [← uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)] at c
  exact c.intervalIntegrable

theorem entropy_segment_deriv {t : ℝ} (ht : t ∈ Ioo 0 1) :
    HasDerivAt (fun r => u.relativeEntropy ν (u.segment v r))
      (∫ x, u.ratio (u.segment v t) x * (u.segment v t).laplacian f x
        ∂(u.segment v t).probability ν) t := by
  let ρ := u.segmentDensity v
  let F := fun r => u.ratio (u.segment v r)
  let e := fun r x => ρ r x * F r x
  let de := fun r x => (F r x + 1) * (ρ r x * (u.segment v r).laplacian f x)
  have c := u.continuous_ratio_segment v
  have ce : ContinuousOn (Function.uncurry e) (Icc 0 1 ×ˢ univ) :=
    (u.exp_ratio_segment u v).mul c
  have cd : ContinuousOn (Function.uncurry de) (Icc 0 1 ×ˢ univ) :=
    (c.add continuousOn_const).mul (u.continuous_segment_operator u v h.twice)
  have d (r : ℝ) (hr : r ∈ Ioo 0 1) (x : M) :
      HasDerivAt (fun s => e s x) (de r x) r := by
    have pos : 0 < ρ r x := Real.exp_pos _
    simpa only [Function.comp_def, e, de, F, ρ, segmentDensity, Real.log_exp] using
      (Real.hasDerivAt_mul_log pos.ne').comp r (h.segment_deriv hr x)
  let p := u.segment v t
  have cancel : (∫ x, de t x ∂u.probability ν) =
      ∫ x, F t x * p.laplacian f x ∂p.probability ν := by
    have lap := p.continuous_laplacian h.twice
    have cF : Continuous (F t) := u.continuous_ratio p
    have i {g : M → ℝ} (cg : Continuous g) : Integrable g (p.probability ν) :=
      cg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← add_zero (∫ x, F t x * p.laplacian f x ∂p.probability ν),
      ← p.mean_lap a.cutoffs ν h.twice, ← integral_add
        (i (g := fun x => F t x * p.laplacian f x) (cF.mul lap)) (i lap)]
    unfold p
    rw [(h.segment (Ioo_subset_Icc_self ht)).probability_ratio a.cutoffs ν,
      integral_exp_density (u.continuous_ratio _)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [de,ρ,segmentDensity,F]
    ring
  have first := TimeIntegral.integral_deriv (ν := u.probability ν) (t := t) (g := de) ce
  rw [interior_Icc] at first
  rw [← cancel]
  exact first (cd.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)) d ht

/-- The moving Laplacian uses the same potential as the moving
probability measure. The reference metric in the logarithm stays fixed. -/
theorem entropy_segment_integral :
    u.relativeEntropy ν v = ∫ t in (0:ℝ)..1,
      ∫ x, u.ratio (u.segment v t) x * (u.segment v t).laplacian f x
        ∂(u.segment v t).probability ν := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (continuous_entropy_segment ν u v) (fun _ ht => h.entropy_segment_deriv ν ht)
    (h.entropy_segment_integrable ν), segment_zero, segment_one]
  simp [relativeEntropy, ratio]

end Represents
end Kahler.ComplexCover.Potential
