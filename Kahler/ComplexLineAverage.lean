module

public import Kahler.CircleBall
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounding a ball integral from complex line integrals

Average the line estimates over all directions in the radius-r ball.
For any complex scalar in the outer half of the unit disc, its image
contains the radius-r/2 ball and the inverse Jacobian is at least one.
This works for arbitrary norms and arbitrary Haar normalization of E.
-/

@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory Metric Set Real
open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [ν.IsAddHaarMeasure]
    {x : E} {r C : ℝ} {f : E → ℝ}

/-- A rotation, a real dilation and a translation. The exponent is the
real dimension, independently of the norm on E. -/
theorem integral_closedBall_complex_smul (f : E → ℝ) (x : E) (r : ℝ)
    {z : ℂ} (hz : 0 < ‖z‖) :
    (∫ v in closedBall (0 : E) r, f (x + z • v) ∂ν) =
      (‖z‖ ^ Module.finrank ℝ E)⁻¹ * ∫ y in closedBall x (‖z‖ * r), f y ∂ν := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have unit : ‖z / (‖z‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self hz.ne']
  have rot := integral_closedBall_rotate ν 0 r (fun v => f (x + ‖z‖ • v)) unit
  simp only [sub_zero, zero_add, ← smul_assoc, Complex.real_smul,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hz.ne')] at rot
  rw [rot, ν.setIntegral_comp_smul_of_pos (fun v => f (x + v)) _ hz,
    smul_eq_mul, smul_closedBall' hz.ne', smul_zero, norm_norm,
    ← (measurePreserving_add_left ν x).setIntegral_image_emb
      (MeasurableEquiv.addLeft x).measurableEmbedding f (closedBall 0 (‖z‖ * r))]
  rw [← vadd_closedBall_zero (‖z‖ * r) x]
  rfl

/-- Ratio of the Haar volume of the direction ball to the area of
the annulus where 1/2 ≤ ‖z‖ ≤ 1. -/
def complexLineFactor (ν : Measure E) (r : ℝ) : ℝ :=
  ν.real (closedBall (0 : E) r) / (3 * π / 4)

omit [BorelSpace E] in
theorem complexLineFactor_pos (hr : 0 < r) : 0 < complexLineFactor ν r := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  exact div_pos (ENNReal.toReal_pos (measure_closedBall_pos ν 0 hr).ne'
    (isCompact_closedBall _ _).measure_lt_top.ne) (by positivity)

private theorem annulus_area :
    volume.real (closedBall (0 : ℂ) 1 \ ball 0 (1/2)) = 3 * π / 4 := by
  rw [measureReal_sdiff (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))
    measurableSet_ball (isCompact_closedBall _ _).measure_lt_top.ne]
  norm_num [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_pow]
  ring

private theorem half_ball_le (hr : 0 < r) (hf : ContinuousOn f (closedBall x r))
    (hn : ∀ y ∈ closedBall x r, 0 ≤ f y) {z : ℂ} (lo : 1/2 ≤ ‖z‖) (hi : ‖z‖ ≤ 1) :
    (∫ y in closedBall x (r/2), f y ∂ν) ≤
      ∫ v in closedBall (0 : E) r, f (x + z • v) ∂ν := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hz := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) lo
  have sub : closedBall x (‖z‖ * r) ⊆ closedBall x r :=
    closedBall_subset_closedBall (mul_le_of_le_one_left hr.le hi)
  have small : closedBall x (r/2) ⊆ closedBall x (‖z‖ * r) := by
    apply closedBall_subset_closedBall
    rw [div_eq_inv_mul, ← one_div]
    exact mul_le_mul_of_nonneg_right lo hr.le
  have nn : 0 ≤ᵐ[ν.restrict (closedBall x (‖z‖ * r))] f :=
    (ae_restrict_mem measurableSet_closedBall).mono fun y hy => hn y (sub hy)
  rw [integral_closedBall_complex_smul ν f x r hz]
  exact (setIntegral_mono_set ((hf.integrableOn_compact (isCompact_closedBall _ _)).mono_set sub)
    nn (ae_of_all _ small)).trans (le_mul_of_one_le_left (integral_nonneg_of_ae nn)
      ((one_le_inv₀ (pow_pos hz _)).mpr (pow_le_one₀ hz.le hi)))

/-- Uniform integral control on all complex discs through x gives
an integral bound on the concentric half ball. -/
theorem integral_closedBall_le_of_complex_lines (hr : 0 < r)
    (hf : ContinuousOn f (closedBall x r)) (hn : ∀ y ∈ closedBall x r, 0 ≤ f y)
    (cap : ∀ v : E, ‖v‖ ≤ r → (∫ z in closedBall (0 : ℂ) 1, f (x + z • v)) ≤ C) :
    (∫ y in closedBall x (r/2), f y ∂ν) ≤ complexLineFactor ν r * C := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let B := closedBall (0 : E) r
  let D := closedBall (0 : ℂ) 1
  let A := D \ ball 0 (1/2)
  let g (v : E) (z : ℂ) := f (x + z • v)
  have cb : IsCompact B := isCompact_closedBall _ _
  have cd : IsCompact D := isCompact_closedBall _ _
  have ca : IsCompact A := cd.diff isOpen_ball
  have maps {v : E} (hv : v ∈ B) {z : ℂ} (hz : z ∈ D) : x + z • v ∈ closedBall x r := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (mem_closedBall_zero_iff.mp hz)).trans
      (mem_closedBall_zero_iff.mp hv)
  have int : Integrable (Function.uncurry g) ((ν.restrict B).prod (volume.restrict A)) := by
    rw [Measure.prod_restrict]
    apply ContinuousOn.integrableOn_compact (cb.prod ca)
    exact hf.comp' (f := fun p : E × ℂ => x + p.2 • p.1) (by fun_prop)
      fun _ h => maps h.1 h.2.1
  have upper : (∫ v in B, ∫ z in A, g v z ∂volume ∂ν) ≤ ν.real B * C := by
    rw [← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on int.integral_prod_left
      (integrableOn_const cb.measure_lt_top.ne) cb.measurableSet fun v hv => ?_
    have cont : ContinuousOn (g v) D :=
      hf.comp' (f := fun z : ℂ => x + z • v) (by fun_prop) fun _ hz => maps hv hz
    refine (setIntegral_mono_set (cont.integrableOn_compact cd) ?_
      (ae_of_all _ sdiff_subset)).trans (cap v (mem_closedBall_zero_iff.mp hv))
    exact (ae_restrict_mem cd.measurableSet).mono fun z hz => hn _ (maps hv hz)
  rw [integral_integral_swap int] at upper
  rw [complexLineFactor, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm,
    ← annulus_area, ← smul_eq_mul, ← setIntegral_const]
  refine le_trans (setIntegral_mono_on (integrableOn_const ca.measure_lt_top.ne)
    int.integral_prod_right ca.measurableSet ?_) upper
  intro z hz
  exact half_ball_le ν hr hf hn (not_lt.mp (mt mem_ball_zero_iff.mpr hz.2))
    (mem_closedBall_zero_iff.mp hz.1)

end Kahler
