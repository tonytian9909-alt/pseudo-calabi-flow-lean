module

public import LCMA.WeakBounded
public import Kahler.ContinuousModulus
import Mathlib.Tactic.Ring

/-! # A lower bound for the essential error from the modulus of continuity

Tian–Zheng (1.5b), first inequality. At distance t^(1/α) the factor t
in the Hölder increment cancels the reciprocal scale of the source.
The exceptional set in the error estimate is allowed to depend on t.
-/

@[expose] public section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory
open scoped ENNReal

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass} {t : ℝ}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  (p : SlicePoisson g E Y) (ht : 0 < t)

local notation "J" => ContinuousMap.toLp 2 (b.probability ν) ℝ

/-- A single upper bound on the error controls all increments at this scale. -/
theorem modulus_le_of_error_le {α D : ℝ} (ha : 0 < α) (smooth : PoissonHolder ν g α D)
    (v : C(X, ℝ)) (zero : (∫ x, v x ∂b.probability ν) = 0)
    {A : ℝ} (hA : 0 ≤ A) (err : essentialError w ν p ht (J v) ≤ ENNReal.ofReal A) :
    continuousModulus v (t ^ α⁻¹) ≤ (2 + D) * A := by
  have av := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (b.probability ν) v
  obtain ⟨y,ey,_,semi⟩ := l2Resolvent_smoothing w ν p ht ha smooth
    ((integral_congr_ae av).trans zero) hA err
  have near := (essentialError_rep_iff w ν p ht rfl ey hA).mp err
  apply continuousModulus_le v (mul_nonneg (add_nonneg zero_le_two smooth.nonneg) hA)
  intro x z short
  have scale := Real.rpow_le_rpow dist_nonneg short ha.le
  rw [Real.rpow_inv_rpow ht.le ha.ne'] at scale
  have inc : |y x - y z| ≤ D * A := by
    refine (semi x z).trans ((mul_le_mul_of_nonneg_left scale
      (mul_nonneg smooth.nonneg (mul_nonneg (inv_pos.mpr ht).le hA))).trans_eq ?_)
    rw [mul_assoc, mul_comm t⁻¹ A, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]
  calc
    _ ≤ |v x - y x| + (|y x - y z| + |y z - v z|) :=
      (abs_sub_le _ (y x) _).trans (add_le_add le_rfl (abs_sub_le _ (y z) _))
    _ ≤ A + (D * A + A) :=
      add_le_add (near x) (add_le_add inc ((abs_sub_comm _ _).le.trans (near z)))
    _ = _ := by ring

theorem modulus_le_error {α D : ℝ} (ha : 0 < α) (smooth : PoissonHolder ν g α D)
    (v : C(X, ℝ)) (zero : (∫ x, v x ∂b.probability ν) = 0) :
    ENNReal.ofReal (continuousModulus v (t ^ α⁻¹)) ≤
      ENNReal.ofReal (2 + D) * essentialError w ν p ht (J v) := by
  have pos := add_pos_of_pos_of_nonneg zero_lt_two smooth.nonneg
  by_cases inf : essentialError w ν p ht (J v) = ∞
  · rw [inf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr pos).ne']
    exact le_top
  have cap := modulus_le_of_error_le w ν p ht ha smooth v zero
    ENNReal.toReal_nonneg (ENNReal.ofReal_toReal inf).ge
  simpa only [ENNReal.ofReal_mul pos.le, ENNReal.ofReal_toReal inf] using ENNReal.ofReal_le_ofReal cap

end LCMA
