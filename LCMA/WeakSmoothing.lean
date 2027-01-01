module

public import LCMA.ErrorCriterion
public import LCMA.WeakPoisson

/-! # The smoothing estimate for the L² resolvent

Finiteness of the essential error suffices. No weak derivative of the
datum or prior continuity of the resolvent output is required.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass} {t : ℝ}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

local notation "H" => Lp ℝ 2 (b.probability ν)

section
variable {ν} {u v : Lp ℝ 2 (b.probability ν)}

/-- (I − tL)v = u gives the bounded-source equation for v. -/
theorem WeakApprox.poisson (h : WeakApprox ν g t u v) (ht : t ≠ 0) :
    -distributionL ν g v = testPairing b ν (t⁻¹ • (u - v)) := by
  rw [map_smul, map_sub, ← weakApprox_iff_dual.mp h, sub_right_comm, sub_self,
    zero_sub, smul_neg, inv_smul_smul₀ ht]

end

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  (p : SlicePoisson g E Y) (ht : 0 < t)

local notation "J" => ContinuousMap.toLp 2 (b.probability ν) ℝ
local notation "R" => l2Resolvent w ν p ht

/-- Equation (1.4a), with any finite upper bound A for the essential error. -/
theorem l2Resolvent_smoothing {α D : ℝ} (ha : 0 < α) (smooth : PoissonHolder ν g α D)
    {u : H} (zero : (∫ x, u x ∂b.probability ν) = 0)
    {A : ℝ} (hn : 0 ≤ A) (err : essentialError w ν p ht u ≤ ENNReal.ofReal A) :
    ∃ v : C(X, ℝ), J v = R u ∧ (∀ x, |v x| ≤ D * (t⁻¹ * A)) ∧
      HolderBound α (D * (t⁻¹ * A)) v := by
  have h := l2Resolvent_weak w ν p ht u
  refine smooth.weak w ν ha (slicePoisson_tests w ν p) (h.mean.trans zero)
    (h.poisson ht.ne') (mul_nonneg (inv_pos.mpr ht).le hn) ?_
  filter_upwards [Lp.coeFn_smul t⁻¹ (u - R u), Lp.coeFn_sub u (R u),
    (essentialError_le_iff w ν p ht hn).mp err] with x hx ex cap
  rw [hx, Pi.smul_apply, ex, Pi.sub_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr ht)]
  exact mul_le_mul_of_nonneg_left cap (inv_pos.mpr ht).le

end LCMA
