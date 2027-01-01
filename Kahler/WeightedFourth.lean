module

public import Kahler.Moment
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic.NormNum

/-! # Transport of squared Lebesgue norms by an exponential density

On a surface, taking χ = 2 requires a background moment at order 4p/(p−1).
The estimate uses only the upper density moment and applies before centering.
-/
@[expose] public section
namespace Kahler
open MeasureTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {ν : Measure X}
  [IsFiniteMeasure ν] [CompactSpace X] [OpensMeasurableSpace X]
  {F g : X → ℝ} {p χ B : ℝ}

/-- Hölder with a density moment of order `p` to transfer squared norms.
The underlying measure need not be normalized. -/
theorem weighted_moment_le (hF : Continuous F) (hg : Continuous g)
    (hp : 1 < p) (hχ : 0 < χ) (hB : (∫ x, Real.exp (p * F x) ∂ν) ≤ B) :
    let r := p / (p-1)
    (∫ x, Real.exp (F x) * |g x| ^ (2*χ) ∂ν) ^ χ⁻¹ ≤
      B ^ (χ*p)⁻¹ * (∫ x, |g x| ^ (2*(χ*r)) ∂ν) ^ (χ*r)⁻¹ := by
  intro r
  have hr : p.HolderConjugate r := .conjExponent hp
  have hc : Continuous (fun x => |g x| ^ (2*χ)) :=
    (Real.continuous_rpow_const (mul_pos zero_lt_two hχ).le).comp hg.abs
  have est := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) hr
    (f := fun x => Real.exp (F x)) (g := fun x => |g x| ^ (2*χ))
    (ae_of_all _ fun _ => (Real.exp_pos _).le)
    (ae_of_all _ fun _ => Real.rpow_nonneg (abs_nonneg _) _)
    (hF.rexp.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have den : (∫ x, Real.exp (F x) ^ p ∂ν) ≤ B := by
    simpa only [mul_comm p, Real.exp_mul] using hB
  have dn : 0 ≤ (∫ x, Real.exp (F x) ^ p ∂ν) :=
    integral_nonneg fun _ => Real.rpow_nonneg (Real.exp_pos _).le _
  have gn : 0 ≤ (∫ x, (|g x| ^ (2*χ)) ^ r ∂ν) :=
    integral_nonneg fun _ => Real.rpow_nonneg (Real.rpow_nonneg (abs_nonneg _) _) _
  have cap := est.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow dn den (one_div_nonneg.mpr (zero_lt_one.trans hp).le))
    (Real.rpow_nonneg gn _))
  have sq := Real.rpow_le_rpow (integral_nonneg fun _ =>
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (abs_nonneg _) _))
    cap (inv_nonneg.mpr hχ.le)
  rw [Real.mul_rpow (Real.rpow_nonneg (dn.trans den) _) (Real.rpow_nonneg gn _),
    ← Real.rpow_mul (dn.trans den), ← Real.rpow_mul gn, one_div, one_div,
    ← mul_inv_rev, ← mul_inv_rev] at sq
  simpa only [← mul_assoc, Real.rpow_mul (abs_nonneg _) _ r] using sq

/-- Fourth moment in the moving volume, in the squared norm convention. -/
theorem weighted_fourth_le (hF : Continuous F) (hg : Continuous g)
    (hp : 1 < p) (hB : (∫ x, Real.exp (p * F x) ∂ν) ≤ B) :
    let r := p / (p-1)
    (∫ x, Real.exp (F x) * |g x| ^ (4:ℝ) ∂ν) ^ (2:ℝ)⁻¹ ≤
      B ^ (2*p)⁻¹ * (∫ x, |g x| ^ (2*(2*r)) ∂ν) ^ (2*r)⁻¹ := by
  simpa only [show (2:ℝ) * 2 = 4 by norm_num] using weighted_moment_le hF hg hp zero_lt_two hB

end Kahler
