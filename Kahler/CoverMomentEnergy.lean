module

public import Kahler.CoverMomentGreen
public import Kahler.CoverShift
public import Kahler.AlphaSup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The Aubin–Mabuchi normalization and the background mean

The average of the global potential along the affine segment of
Kähler metrics decreases. Its parameter integral is therefore between
the moving and background means. An alpha-invariant bound independently
controls the distance of the supremum from the background mean.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Set MeasureTheory TimeIntegral

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {b u : a.Potential} {φ : M → ℝ}
  [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

def segmentMean (b u : a.Potential) (φ : M → ℝ) (r : ℝ) :=
  ∫ x, φ x ∂(b.segment u r).probability ν

/-- The primitive of the Monge–Ampère form along the straight segment,
with zero value at the background potential. -/
def aubinMabuchi (b u : a.Potential) (φ : M → ℝ) : ℝ :=
  ∫ r in (0:ℝ)..1, b.segmentMean ν u φ r

namespace Represents

variable [Nonempty M] (h : b.Represents u φ)
include w h

theorem segmentMean_antitone :
    ContinuousOn (b.segmentMean ν u φ) (Icc 0 1) ∧
    AntitoneOn (b.segmentMean ν u φ) (Icc 0 1) := by
  have hp (i) := (h.smooth i).of_le (show (2 : WithTop ℕ∞) ≤ 4 by norm_num)
  let ρ := b.segmentDensity u
  let z := fun r x => ρ r x * φ x
  let dz := fun r x => speed ρ r x * φ x
  let q := fun r => ∫ x, z r x ∂b.probability ν
  have val : EqOn (b.segmentMean ν u φ) q (Icc 0 1) := by
    intro t ht
    rw [segmentMean, (h.segment ht).probability_ratio w ν,
      integral_exp_density (b.continuous_ratio _)]
    rfl
  have ds := b.segmentDensity_chart u
  have cs := a.time_continuousOn (φ := ρ) (I := Icc 0 1) (fun i => (ds i).continuousOn)
  have reg := a.time_regular (φ := ρ) (I := Icc 0 1)
    (fun i => (ds i).mono (prod_mono interior_subset Subset.rfl))
  have cz : ContinuousOn (Function.uncurry z) (Icc 0 1 ×ˢ univ) :=
    cs.mul ((a.continuous_test hp).comp continuous_snd).continuousOn
  have cd : ContinuousOn (Function.uncurry dz) (interior (Icc 0 1) ×ˢ univ) :=
    reg.2.1.mul ((a.continuous_test hp).comp continuous_snd).continuousOn
  have cq : ContinuousOn q (Icc 0 1) :=
    continuousOn_integral_of_compact_support (μ := b.probability ν) isCompact_univ cz
      (fun _ _ _ hx => absurd (mem_univ _) hx)
  have dq (t) (ht : t ∈ interior (Icc (0:ℝ) 1)) :
      HasDerivAt q (∫ x, dz t x ∂b.probability ν) t :=
    integral_deriv (g := dz) cz cd
      (fun r hr x => (reg.2.2 r hr x).hasDerivAt.mul_const (φ x)) ht
  have mono : AntitoneOn q (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) cq (fun t ht =>
      (dq t ht).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(dq t ht).deriv]
    rw [interior_Icc] at ht
    let v := b.segment u t
    have e : (∫ x, dz t x ∂b.probability ν) =
        ∫ x, φ x * v.laplacian φ x ∂v.probability ν := by
      unfold v
      rw [(h.segment (Ioo_subset_Icc_self ht)).probability_ratio w ν,
        integral_exp_density (b.continuous_ratio _)]
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      unfold dz speed ρ
      rw [(h.segment_deriv ht x).deriv, segmentDensity, mul_assoc, mul_comm _ (φ x)]
    rw [e, probability, integral_smul_measure, v.integral_gradEnergy hp w ν, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg
      (neg_nonpos.mpr (integral_nonneg (v.gradEnergy_nonneg φ)))
  refine ⟨cq.congr val, ?_⟩
  intro s hs t ht st
  rw [val hs, val ht]
  exact mono hs ht st

theorem energy_bounds :
    (∫ x, φ x ∂u.probability ν) ≤ b.aubinMabuchi ν u φ ∧
    b.aubinMabuchi ν u φ ≤ ∫ x, φ x ∂b.probability ν := by
  obtain ⟨c, mono⟩ := h.segmentMean_antitone w ν
  have int : IntervalIntegrable (b.segmentMean ν u φ) MeasureTheory.volume 0 1 :=
    (show ContinuousOn _ (uIcc (0:ℝ) 1) by rwa [uIcc_of_le zero_le_one]).intervalIntegrable
  have le := intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_const (c := b.segmentMean ν u φ 1)) int
    (fun _ ht => mono ht (right_mem_Icc.mpr zero_le_one) ht.2)
  have ge := intervalIntegral.integral_mono_on zero_le_one int
    (intervalIntegrable_const (c := b.segmentMean ν u φ 0))
    (fun _ ht => mono (left_mem_Icc.mpr zero_le_one) ht ht.1)
  simpa only [intervalIntegral.integral_const, sub_zero, one_smul, aubinMabuchi,
    segmentMean, segment_zero, segment_one] using And.intro le ge

end Represents

/-- Smooth positive Kähler potentials in the fixed class. -/
def admissible (b : a.Potential) (φ : M → ℝ) : Prop := ∃ u, b.Represents u φ

/-- The α-invariant on sup-normalized potentials implies a uniform
upper bound after subtracting the background mean. -/
theorem sup_of_alpha [Nonempty M] (b : a.Potential)
    (alpha : AlphaInvariant (fun f => ∫ x, f x ∂b.probability ν) b.admissible) :
    ∃ C : ℝ, 0 < C ∧ ∀ φ, b.admissible φ →
      ∀ x, φ x ≤ (∫ y, φ y ∂b.probability ν) + C := by
  obtain ⟨C,hC,bound⟩ := alpha.sup_of_sub_const (by
    rintro φ ⟨u,h⟩ s
    exact ⟨_,h.shift s⟩)
  refine ⟨C,hC,?_⟩
  rintro φ ⟨u,h⟩
  exact bound φ ⟨u,h⟩ (a.continuous_test (fun i =>
    (h.smooth i).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)))

end Kahler.ComplexCover.Potential
