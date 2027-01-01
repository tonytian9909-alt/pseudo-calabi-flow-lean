module

public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Moment growth after adding a nonnegative block

For the time integral in Tian–Zheng, Lemma 5.19, the increment has
mass at most the length of the new time interval. Only this mass and
its pairing with the full partial sum enter the bound. This avoids
differentiating a power of a time integral under the integral sign.
-/
@[expose] public section
namespace Kahler.HeatBlockMoment
open MeasureTheory

variable {q A x y : ℝ}

/-- The tangent at the new sum controls the increment of the moment. -/
theorem increment (hq : 0 < q) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x+y)^(1+q) ≤ x^(1+q) + (1+q) * y * (x+y)^q := by
  have hp : 0 < 1 + q := add_pos one_pos hq
  rcases (add_nonneg hx hy).eq_or_lt with hz|hz
  · rw [← hz,Real.zero_rpow hp.ne',Real.zero_rpow hq.ne',mul_zero,add_zero]
    exact Real.rpow_nonneg hx _
  have h := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ x/(x+y)-1 by linarith only [div_nonneg hx hz.le]) (le_add_of_nonneg_right hq.le)
  rw [add_sub_cancel, Real.div_rpow hx hz.le, le_div_iff₀ (Real.rpow_pos_of_pos hz _)] at h
  apply sub_le_iff_le_add.mp
  refine le_trans ?_ h
  rw [Real.rpow_one_add' hz.le hp.ne']
  field_simp
  exact le_of_eq (by ring)

/-- Concave tangent with a positive reference level. Its two
coefficients are nonnegative even at the endpoint q = 1. -/
theorem tangent (hq : 0 < q) (hi : q ≤ 1) (hA : 0 < A) (hx : 0 ≤ x) :
    x^q ≤ A^q * (1-q) + (A^q * q / A) * x := by
  have h := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ x/A-1 by linarith only [div_nonneg hx hA.le]) hq.le hi
  rw [add_sub_cancel, Real.div_rpow hx hA.le, div_le_iff₀ (Real.rpow_pos_of_pos hA _)] at h
  exact h.trans_eq (by ring)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {U V : X → ℝ} {r : ℝ}

theorem integrable_abs (hq : 0 < q) (hi : q ≤ 1) (mem : MemLp U 2 μ) :
    Integrable (fun x => |U x|^(1+q)) μ := by
  simp only [← Real.norm_eq_abs]
  refine integrable_norm_rpow_of_le mem.aestronglyMeasurable
    (add_nonneg zero_le_one hq.le) (by norm_num : (0:ℝ) ≤ 2) (by linarith) ?_
  simpa using mem.integrable_norm_rpow'

theorem integrable (hq : 0 < q) (hi : q ≤ 1) (mem : MemLp U 2 μ)
    (hu : ∀ᵐ x ∂μ, 0 ≤ U x) : Integrable (fun x => U x ^ (1+q)) μ := by
  refine (integrable_abs hq hi mem).congr ?_
  filter_upwards [hu] with x hx
  rw [abs_of_nonneg hx]

/-- A discrete form of (5.41). The mass need not be strictly positive.
No normalization of the ambient measure is assumed. -/
theorem increase (hq : 0 < q) (hi : q ≤ 1) (hA : 0 < A)
    (mu : MemLp U 2 μ) (mv : MemLp V 2 μ)
    (hu : ∀ᵐ x ∂μ, 0 ≤ U x) (hv : ∀ᵐ x ∂μ, 0 ≤ V x)
    (mass : (∫ x, V x ∂μ) ≤ r)
    (pair : (∫ x, V x * (U x + V x) ∂μ) ≤ r * A) :
    (∫ x, (U x + V x) ^ (1+q) ∂μ) ≤ (∫ x, U x ^ (1+q) ∂μ) + (1+q) * r * A^q := by
  let c := (1+q) * (A^q * (1-q))
  let d := (1+q) * (A^q * q / A)
  have hp := add_nonneg zero_le_one hq.le
  have hc : 0 ≤ c := mul_nonneg hp
    (mul_nonneg (Real.rpow_nonneg hA.le _) (sub_nonneg.mpr hi))
  have hd : 0 ≤ d := mul_nonneg hp
    (div_nonneg (mul_nonneg (Real.rpow_nonneg hA.le _) hq.le) hA.le)
  have whole : MemLp (fun x => U x + V x) 2 μ := mu.add mv
  have nn : ∀ᵐ x ∂μ, 0 ≤ U x + V x :=
    (hu.and hv).mono fun _ h => add_nonneg h.1 h.2
  have prod : Integrable (fun x => V x * (U x + V x)) μ := mv.integrable_mul whole
  have i := integrable hq hi mu hu
  have j := (mv.integrable (by norm_num)).const_mul c
  have k := prod.const_mul d
  refine (integral_mono_ae (integrable hq hi whole nn) (i.add (j.add k)) ?_).trans ?_
  · filter_upwards [hu,hv] with x hx hy
    refine (increment hq hx hy).trans (add_le_add le_rfl ?_)
    exact (mul_le_mul_of_nonneg_left (tangent hq hi hA (add_nonneg hx hy))
      (mul_nonneg hp hy)).trans_eq (by dsimp [c,d]; ring)
  rw [integral_add' i (j.add k), integral_add' j k, integral_const_mul, integral_const_mul]
  refine add_le_add le_rfl ((add_le_add (mul_le_mul_of_nonneg_left mass hc)
    (mul_le_mul_of_nonneg_left pair hd)).trans_eq ?_)
  dsimp [c,d]
  field_simp
  ring

end Kahler.HeatBlockMoment
