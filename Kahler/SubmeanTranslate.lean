module

public import Kahler.Pluripotential.CirclePSH
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod

/-! # Submean inequalities under averaging of translated functions

The angular variable and the translating parameter need not be related.
The integrand on their product is measurable for bounded Borel data.
Continuity of the original potential is unnecessary.
-/
@[expose] public section
namespace Kahler.CircleSubmeanOn
open MeasureTheory Metric Real Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [MeasurableSpace E] [BorelSpace E] {U V : Set E} {u : E → ℝ}

section
variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ] {a : Y → E}

/-- Integrate translated submean inequalities. It suffices that almost
every translation sends the entire test domain into the original one. -/
theorem average_of_ae (h : CircleSubmeanOn U u) (hu : Measurable u)
    {C : ℝ} (bd : ∀ x, ‖u x‖ ≤ C) (ha : Measurable a)
    (maps : ∀ᵐ y ∂μ, MapsTo (fun x => x - a y) V U) :
    CircleSubmeanOn V (fun x => ∫ y, u (x - a y) ∂μ) := by
  intro x v r hr inside
  let σ : Measure ℝ := volume.restrict (Ioc 0 (2*π))
  let f (y : Y) (θ : ℝ) := u (x + circleMap 0 r θ • v - a y)
  have m : Measurable (Function.uncurry f) := by
    have c : Continuous (fun p : E × ℝ => x + circleMap 0 r p.2 • v - p.1) := by fun_prop
    exact hu.comp (c.measurable.comp ((ha.comp measurable_fst).prodMk measurable_snd))
  have hi : Integrable (Function.uncurry f) (μ.prod σ) :=
    (integrable_const C).mono' m.aestronglyMeasurable (ae_of_all _ fun _ => bd _)
  have hx : Integrable (fun y => u (x - a y)) μ :=
    (integrable_const C).mono'
      (hu.comp ((continuous_const.sub continuous_id).measurable.comp ha)).aestronglyMeasurable
      (ae_of_all _ fun _ => bd _)
  rw [circleAverage_def,intervalIntegral.integral_of_le two_pi_pos.le,smul_eq_mul]
  change _ ≤ (2*π)⁻¹ * ∫ θ, ∫ y, f y θ ∂μ ∂σ
  rw [← integral_integral_swap hi, ← integral_const_mul]
  refine integral_mono_ae hx (hi.integral_prod_left.const_mul _) ?_
  filter_upwards [maps] with y hy
  have rhs := h (x - a y) v r hr (fun z hz => by
    rw [sub_add_eq_add_sub]
    exact hy (inside z hz))
  simpa only [circleAverage_def,intervalIntegral.integral_of_le two_pi_pos.le,
    smul_eq_mul,sub_add_eq_add_sub,f,σ] using rhs

/-- A probability average of translated unit-interval tests retains
the center inequality on every affine disc in the smaller domain. -/
theorem average (h : CircleSubmeanOn U u) (hu : Measurable u) (bd : ∀ x, u x ∈ Icc (0:ℝ) 1)
    (ha : Measurable a) (maps : ∀ y, MapsTo (fun x => x - a y) V U) :
    CircleSubmeanOn V (fun x => ∫ y, u (x - a y) ∂μ) :=
  h.average_of_ae hu (C := 1)
    (fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (bd x).1]; exact (bd x).2)
    ha (ae_of_all _ maps)

end

/-- The same smoothing radius works for all centers in V. The Haar
normalization cancels in the ball average. -/
theorem ball_mean [FiniteDimensional ℂ E] (h : CircleSubmeanOn U u)
    (hu : Measurable u) (bd : ∀ x, u x ∈ Icc (0:ℝ) 1)
    (ν : Measure E) [ν.IsAddHaarMeasure] {r : ℝ} (hr : 0 < r)
    (inside : ∀ x ∈ V, closedBall x r ⊆ U) :
    CircleSubmeanOn V (fun x => ⨍ y in closedBall (0:E) r, u (x-y) ∂ν) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let S := closedBall (0:E) r
  let μ := (ν S)⁻¹ • ν.restrict S
  have : IsProbabilityMeasure μ := by
    constructor
    rw [show μ = (ν S)⁻¹ • ν.restrict S from rfl, smul_apply, smul_eq_mul,
      Measure.restrict_apply_univ, ENNReal.inv_mul_cancel (measure_closedBall_pos ν 0 hr).ne'
        (isCompact_closedBall (0:E) r).measure_lt_top.ne]
  have mem : ∀ᵐ y ∂μ, y ∈ S := Measure.ae_smul_measure
    (ae_restrict_mem measurableSet_closedBall) _
  simp_rw [setAverage_eq']
  refine h.average_of_ae hu (C := 1)
    (fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (bd x).1]; exact (bd x).2)
    (μ := μ) (a := id) measurable_id ?_
  filter_upwards [mem] with y hy
  intro x hx
  refine inside x hx ?_
  simpa only [id_eq, mem_closedBall, dist_eq_norm, sub_right_comm x y x,
    sub_self, zero_sub, norm_neg, sub_zero, S] using hy

end Kahler.CircleSubmeanOn
