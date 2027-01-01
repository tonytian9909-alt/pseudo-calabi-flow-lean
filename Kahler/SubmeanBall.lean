module

public import Kahler.CircleBall
public import Kahler.Pluripotential.CirclePSH
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Ball regularization before continuity of a submean function

A positive-radius ball mean is continuous even when the original bounded
function is merely measurable. For a function satisfying disc submeans
the same mean is a pointwise majorant wherever the closed ball fits.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Metric Set Real Filter
open scoped Topology

/-- For moving balls the indicator changes discontinuously only on the
limiting sphere. No continuity of the integrand is needed. -/
theorem continuous_integral_closedBall {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {r : ℝ} {f : X → ℝ}
    (null : ∀ x, μ (sphere x r) = 0)
    (int : ∀ x s, IntegrableOn f (closedBall x s) μ) :
    Continuous (fun x => ∫ y in closedBall x r, f y ∂μ) := by
  have h (x : X) (s : ℝ) : Integrable ((closedBall x s).indicator f) μ :=
    (integrable_indicator_iff measurableSet_closedBall).mpr (int x s)
  simp_rw [← integral_indicator measurableSet_closedBall]
  refine continuous_iff_continuousAt.mpr fun x => continuousAt_of_dominated
    (Eventually.of_forall fun z => (h z r).aestronglyMeasurable) ?_ (h x (r+1)).norm ?_
  · filter_upwards [ball_mem_nhds x zero_lt_one] with z hz
    refine ae_of_all _ fun y => ?_
    rw [norm_indicator_eq_indicator_norm,norm_indicator_eq_indicator_norm]
    exact indicator_le_indicator_of_subset
      (closedBall_subset_closedBall' (add_le_add_right (mem_ball.mp hz).le r))
      (fun _ => norm_nonneg _) y
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp (null x)] with y hy
    have ne : dist y x ≠ r := hy
    have map : ContinuousAt (fun z => dist y z) x := continuous_const.continuousAt.dist continuousAt_id
    rcases ne.lt_or_gt with lt | gt
    · refine (continuousAt_const (y := f y)).congr ?_
      filter_upwards [map.eventually (gt_mem_nhds lt)] with z hz using
        (indicator_of_mem (mem_closedBall.mpr hz.le) f).symm
    · refine (continuousAt_const (y := (0:ℝ))).congr ?_
      filter_upwards [map.eventually (lt_mem_nhds gt)] with z hz using
        (indicator_of_notMem (mt mem_closedBall.mp hz.not_ge) f).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {U : Set E} {u : E → ℝ} {r : ℝ} {x : E}

/-- Reflection followed by translation preserves the chosen Haar unit. -/
theorem integral_closedBall_sub (ν : Measure E) [ν.IsAddHaarMeasure] (u : E → ℝ)
    (x : E) (r : ℝ) :
    (∫ y in closedBall (0:E) r, u (x-y) ∂ν) = ∫ y in closedBall x r, u y ∂ν := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let e := (LinearIsometryEquiv.neg ℝ (E := E)).toIsometryEquiv.trans (IsometryEquiv.addLeft x)
  have fix : e 0 = x := by change x + -(0:E) = x; simp
  have eq := (measurePreserving_addHaar_isometryEquiv ν e).setIntegral_image_emb
    e.toHomeomorph.measurableEmbedding u (closedBall (0:E) r)
  rw [e.image_closedBall,fix] at eq
  simp only [sub_eq_add_neg]
  exact eq.symm

private theorem unit_bound {α : Type*} {f : α → ℝ} (bd : ∀ y, f y ∈ Icc (0:ℝ) 1) (z : α) :
    ‖f z‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (bd z).1]
  exact (bd z).2

theorem continuous_ball_mean (ν : Measure E) [ν.IsAddHaarMeasure]
    (hu : Measurable u) (bd : ∀ y, u y ∈ Icc (0:ℝ) 1) (hr : 0 < r) :
    Continuous (fun x => ⨍ y in closedBall (0:E) r, u (x-y) ∂ν) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  simp_rw [setAverage_eq, integral_closedBall_sub,smul_eq_mul]
  apply continuous_const.fun_mul
  exact continuous_integral_closedBall (fun x => ν.addHaar_sphere_of_ne_zero x hr.ne')
    fun _ _ => IntegrableOn.of_bound measure_closedBall_lt_top hu.aestronglyMeasurable 1
      (ae_of_all _ (unit_bound bd))

/-- The circle of directions is integrated before the center moves.
The bound supplies integrability for Fubini on the compact product. -/
theorem CircleSubmeanOn.le_ball_mean (h : CircleSubmeanOn U u) (ν : Measure E)
    [ν.IsAddHaarMeasure] (hu : Measurable u) (bd : ∀ y, u y ∈ Icc (0:ℝ) 1)
    (hr : 0 < r) (inc : closedBall x r ⊆ U) :
    u x ≤ ⨍ y in closedBall (0:E) r, u (x-y) ∂ν := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let g (y : E) (θ : ℝ) := u (x + circleMap 0 1 θ • (y - x))
  have pos : 0 < 2 * π := two_pi_pos
  have int : Integrable (Function.uncurry g)
      ((ν.restrict (closedBall x r)).prod (volume.restrict (Icc 0 (2 * π)))) := by
    rw [Measure.prod_restrict]
    apply IntegrableOn.of_bound ((isCompact_closedBall x r).prod isCompact_Icc).measure_lt_top _ 1
    · exact ae_of_all _ fun _ => unit_bound bd _
    · exact (hu.comp (show Continuous
        (fun p : E × ℝ => x + circleMap 0 1 p.2 • (p.1 - x)) by fun_prop).measurable).aestronglyMeasurable
  have mean (y : E) (hy : y ∈ closedBall x r) :
      u x ≤ (2 * π)⁻¹ * ∫ θ in Icc 0 (2 * π), g y θ := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le pos.le]
    exact h x (y-x) 1 zero_lt_one fun z hz =>
      inc (smul_sub_mem_closedBall hy (mem_closedBall_zero_iff.mp hz))
  have mv : 0 < ν.real (closedBall x r) :=
    ENNReal.toReal_pos (measure_closedBall_pos ν x hr).ne' measure_closedBall_lt_top.ne
  rw [setAverage_eq, integral_closedBall_sub, ← ν.addHaar_real_closedBall_center x,
    smul_eq_mul, le_inv_mul_iff₀ mv, ← smul_eq_mul, ← setIntegral_const]
  refine (setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne)
    (int.integral_prod_left.const_mul _) measurableSet_closedBall mean).trans_eq ?_
  have eq (θ : ℝ) : (∫ y in closedBall x r, g y θ ∂ν) = ∫ y in closedBall x r, u y ∂ν :=
    integral_closedBall_rotate ν x r u (z := circleMap 0 1 θ) (by simp [norm_circleMap_zero])
  simp only [Function.uncurry_apply_pair]
  rw [integral_const_mul, integral_integral_swap int]
  simp only [eq,setIntegral_const,volume_real_Icc,sub_zero,max_eq_left pos.le,smul_eq_mul,
    inv_mul_cancel_left₀ pos.ne']

end Kahler
