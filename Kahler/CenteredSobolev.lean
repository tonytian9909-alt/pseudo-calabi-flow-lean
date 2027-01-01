module

public import Kahler.Sobolev.MovingPoincare
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Centered Sobolev estimates on probability slices

A single bound with the moving mean subtracted implies both the variance
bound and the inhomogeneous estimate. No comparison of volume densities
or choice of reference mean is needed.
-/

@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
  {χ C : ℝ}

/-- The squared norm at exponent 2χ in the moment convention. -/
private theorem lpNorm_sq_moment {v : X → ℝ} (hv : AEStronglyMeasurable v ν)
    (hχ : 0 < χ) :
    lpNorm v (ENNReal.ofReal (2*χ)) ν ^ 2 =
      (moment ν (2*χ) (fun x => |v x|)) ^ χ⁻¹ := by
  have hp := mul_pos zero_lt_two hχ
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hv, ENNReal.toReal_ofReal hp.le]
  simp only [Real.norm_eq_abs]
  change ((moment ν (2*χ) (fun x => |v x|)) ^ (2*χ)⁻¹) ^ 2 = _
  rw [← Real.rpow_mul_natCast (moment_nonneg ν _ (fun x => abs_nonneg (v x)))]
  simp [mul_inv_rev]

variable [TopologicalSpace X]

/-- Replacing any reference constant by the mean under the target probability
measure costs at most two in norm, hence four in the squared estimate. -/
theorem centered_moment_le (μ : Measure X) [IsProbabilityMeasure μ]
    [CompactSpace X] [OpensMeasurableSpace X] {v : X → ℝ} (hv : Continuous v)
    {χ : ℝ} (hχ : 1 < χ) (c : ℝ) :
    (moment μ (2*χ) (fun x => |v x - ∫ y, v y ∂μ|)) ^ χ⁻¹ ≤
      4 * (moment μ (2*χ) (fun x => |v x - c|)) ^ χ⁻¹ := by
  let p := ENNReal.ofReal (2*χ)
  let u (x : X) := v x - c
  let m := ∫ y, u y ∂μ
  have hp : 1 ≤ p := ENNReal.one_le_ofReal.mpr (by linarith only [hχ])
  have hu : Continuous u := hv.sub continuous_const
  have mem : MemLp u p μ := hu.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm : ‖m‖ ≤ lpNorm u p μ := by
    calc
      _ ≤ lpNorm u 1 μ := by
        rw [lpNorm_one_eq_integral_norm mem.aestronglyMeasurable]
        exact norm_integral_le_integral_norm _
      _ ≤ _ := ENNReal.toReal_mono mem.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hp)
  have tri : lpNorm (u - fun _ => m) p μ ≤ 2 * lpNorm u p μ := by
    refine (lpNorm_sub_le mem hp).trans ?_
    rw [lpNorm_const' (zero_lt_one.trans_le hp).ne' ENNReal.ofReal_ne_top,
      probReal_univ, Real.one_rpow, mul_one, two_mul]
    exact add_le_add_right hm _
  have eq : (u - fun _ => m) = fun x => v x - ∫ y, v y ∂μ := by
    have vi := hv.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
    funext x
    change v x - c - (∫ y, v y - c ∂μ) = _
    rw [integral_sub vi (integrable_const _), integral_const, probReal_univ, one_smul,
      sub_sub_sub_cancel_right]
  have sq := pow_le_pow_left₀ lpNorm_nonneg tri 2
  have hc : Continuous (fun x => v x - ∫ y, v y ∂μ) := hv.sub continuous_const
  rw [eq, lpNorm_sq_moment hc.aestronglyMeasurable (zero_lt_one.trans hχ),
    mul_pow, lpNorm_sq_moment mem.aestronglyMeasurable (zero_lt_one.trans hχ)] at sq
  simpa only [show (2:ℝ)^2 = 4 by norm_num, u] using sq

namespace MovingSlice

/-- Centered Sobolev inequality with the moving probability measure. -/
def CenteredSobolev (a : MovingSlice ν) (χ C : ℝ) : Prop :=
  ∀ v, a.Admissible v →
    (moment a.volume (2*χ) (fun x => |v x - ∫ y, v y ∂a.volume|)) ^ χ⁻¹ ≤
      C * a.energy v

variable [CompactSpace X] [OpensMeasurableSpace X] {a : MovingSlice ν}

/-- Passing to the second moment on a probability space costs no factor. -/
theorem CenteredSobolev.poincare (h : a.CenteredSobolev χ C) (hχ : 1 < χ) :
    a.Poincare C := by
  intro v hv
  let u (x : X) := v x - ∫ y, v y ∂a.volume
  have hu : Continuous u := hv.2.1.sub continuous_const
  have mem : MemLp u (ENNReal.ofReal (2*χ)) a.volume :=
    hu.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have cmp : lpNorm u (ENNReal.ofReal (2*1)) a.volume ≤
      lpNorm u (ENNReal.ofReal (2*χ)) a.volume :=
    ENNReal.toReal_mono mem.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hχ.le zero_le_two)))
  have sq := pow_le_pow_left₀ lpNorm_nonneg cmp 2
  rw [lpNorm_sq_moment mem.aestronglyMeasurable one_pos,
    lpNorm_sq_moment mem.aestronglyMeasurable (zero_lt_one.trans hχ)] at sq
  refine le_trans ?_ (h v hv)
  simpa only [mul_one, inv_one, Real.rpow_one, moment, Real.rpow_two, sq_abs, u] using sq

/-- Scalar Cauchy–Schwarz for splitting off the mean. -/
private theorem add_sq_bound {x y E : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ C)
    (he : 0 ≤ E) (h : y^2 ≤ C * E) :
    (x+y)^2 ≤ (C+1) * (E + x^2) := by
  have hle : y ≤ Real.sqrt C * Real.sqrt E := by
    rw [← Real.sqrt_mul hc, ← Real.sqrt_sq hy]
    exact Real.sqrt_le_sqrt h
  refine (pow_le_pow_left₀ (add_nonneg hx hy) (add_le_add_right hle x) 2).trans ?_
  calc
    _ ≤ (x+Real.sqrt C * Real.sqrt E)^2 + (x*Real.sqrt C-Real.sqrt E)^2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    _ = (Real.sqrt C ^ 2 + 1) * (Real.sqrt E ^ 2 + x^2) := by ring
    _ = _ := by rw [Real.sq_sqrt hc, Real.sq_sqrt he]

/-- Minkowski separates the constant part. Its squared norm is bounded by
the second moment, so the final coefficient is C + 1. -/
theorem CenteredSobolev.sobolev (h : a.CenteredSobolev χ C)
    (hχ : 1 < χ) (hC : 0 ≤ C) : a.Sobolev χ (C+1) := by
  intro v hv
  let m := ∫ y, v y ∂a.volume
  let u : X → ℝ := v - fun _ => m
  have hu : Continuous u := hv.2.1.sub continuous_const
  have hm : |m|^2 ≤ ∫ x, v x ^ 2 ∂a.volume := by
    rw [sq_abs]
    have nonneg : 0 ≤ ∫ x, (v x - m)^2 ∂a.volume := integral_nonneg fun _ => sq_nonneg _
    rw [shifted_square hv.2.1 m] at nonneg
    unfold m at *
    linarith only [nonneg]
  let p := ENNReal.ofReal (2*χ)
  have hp : 1 ≤ p := ENNReal.one_le_ofReal.mpr (by linarith only [hχ])
  have tri : lpNorm v p a.volume ≤ |m| + lpNorm u p a.volume := by
    have s := lpNorm_le_lpNorm_add_lpNorm_sub' (f := v) (μ := a.volume) (memLp_const m) hp
    rw [lpNorm_const' (zero_lt_one.trans_le hp).ne' ENNReal.ofReal_ne_top] at s
    simpa only [probReal_univ, Real.one_rpow, mul_one, Real.norm_eq_abs] using s
  have cap : lpNorm u p a.volume ^ 2 ≤ C * a.energy v := by
    rw [lpNorm_sq_moment hu.aestronglyMeasurable (zero_lt_one.trans hχ)]
    exact h v hv
  rw [← lpNorm_sq_moment hv.2.1.aestronglyMeasurable (zero_lt_one.trans hχ)]
  exact (pow_le_pow_left₀ lpNorm_nonneg tri 2).trans
    ((add_sq_bound (abs_nonneg m) lpNorm_nonneg hC (integral_nonneg fun _ => sq_nonneg _) cap).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right hm _) (add_nonneg hC zero_le_one)))

end MovingSlice

/-- A common gain for centered moments gives both estimates for
an arbitrary family of probability slices. The constants are C
and C+1, with the same density moment threshold. -/
theorem uniform_moving_of_centered [CompactSpace X] [OpensMeasurableSpace X]
    [IsProbabilityMeasure ν] {H : Type*} {a : H → MovingSlice ν} {n : ℕ}
    (hn : 0 < n) (hχ : 1 < χ)
    (sub : if n = 1 then χ = 2 else χ < (n : ℝ) / (n - 1 : ℝ))
    (cap : ∀ p B : ℝ, 1 < p → 0 < B → ∃ C : ℝ, 0 ≤ C ∧
      ∀ v, (a v).densityMoment p ≤ B → (a v).CenteredSobolev χ C) :
    UniformMovingPoincare a ∧ UniformMovingSobolev n a := by
  refine ⟨fun p B hp hB => ?_,hn,fun p B hp hB => ?_⟩
  · obtain ⟨C,hC,bd⟩ := cap p B hp hB
    exact ⟨C,hC,fun v hv => (bd v hv).poincare hχ⟩
  · obtain ⟨C,hC,bd⟩ := cap p B hp hB
    exact ⟨χ,C+1,hχ,add_nonneg hC zero_le_one,sub,fun v hv => (bd v hv).sobolev hχ hC⟩

end Kahler
