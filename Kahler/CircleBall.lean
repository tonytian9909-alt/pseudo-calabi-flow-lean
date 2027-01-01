module

public import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.Complex.Circle
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Hausdorff

/-! # From circle means to ball means

Each unit complex scalar rotates the entire ball isometrically, even for
non-Euclidean norms. Averaging this change of variables over the angle
avoids normalizing the Haar measure or choosing polar coordinates.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Metric Set Real

/-- Haar measure on a real normed space of finite dimension is a scalar
multiple of Hausdorff measure, hence is invariant under any self-isometry. -/
theorem measurePreserving_addHaar_isometryEquiv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [ν.IsAddHaarMeasure] (e : E ≃ᵢ E) :
    MeasurePreserving e ν ν := by
  refine ⟨e.continuous.measurable, ?_⟩
  rw [Measure.isAddLeftInvariant_eq_smul ν (Measure.hausdorffMeasure (Module.finrank ℝ E)),
    Measure.map_smul _ e.continuous.aemeasurable, e.map_hausdorffMeasure]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [ν.IsAddHaarMeasure]
  {x : E} {r a : ℝ} {f : E → ℝ}

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
theorem smul_sub_mem_closedBall {y : E} {t : ℂ} (hy : y ∈ closedBall x r) (ht : ‖t‖ ≤ 1) :
    x + t • (y - x) ∈ closedBall x r := by
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans (mem_closedBall_iff_norm.mp hy)

theorem integral_closedBall_rotate (x : E) (r : ℝ) (f : E → ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    (∫ y in closedBall x r, f (x + z • (y - x)) ∂ν) = ∫ y in closedBall x r, f y ∂ν := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let c : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
  let e := ((IsometryEquiv.subRight x).trans (IsometryEquiv.constSMul c)).trans
    (IsometryEquiv.addLeft x)
  have fix : e x = x := by
    change x + z • (x - x) = x
    simp
  have eq := (measurePreserving_addHaar_isometryEquiv ν e).setIntegral_image_emb
    e.toHomeomorph.measurableEmbedding f (closedBall x r)
  rw [e.image_closedBall, fix] at eq
  exact eq.symm

/-- Integrating the circle means of a continuous function recovers its ball integral. -/
theorem integral_circleAverage_closedBall (hf : ContinuousOn f (closedBall x r)) :
    let m := fun y => circleAverage (fun t : ℂ => f (x + t • (y - x))) 0 1
    IntegrableOn m (closedBall x r) ν ∧
      (∫ y in closedBall x r, m y ∂ν) = ∫ y in closedBall x r, f y ∂ν := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  intro m
  let g (y : E) (θ : ℝ) := f (x + circleMap 0 1 θ • (y - x))
  have pos : 0 < 2 * π := two_pi_pos
  have avg : m = fun y => (2 * π)⁻¹ * ∫ θ in Icc 0 (2 * π), g y θ := by
    funext y
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le pos.le]
    rfl
  have int : Integrable (Function.uncurry g)
      ((ν.restrict (closedBall x r)).prod (volume.restrict (Icc 0 (2 * π)))) := by
    rw [Measure.prod_restrict]
    apply ContinuousOn.integrableOn_compact ((isCompact_closedBall x r).prod isCompact_Icc)
    apply hf.comp' (f := fun p : E × ℝ => x + circleMap 0 1 p.2 • (p.1 - x))
      (by fun_prop)
    rintro ⟨y, θ⟩ ⟨hy, _⟩
    exact smul_sub_mem_closedBall hy (by simp [norm_circleMap_zero])
  have eq (θ : ℝ) : (∫ y in closedBall x r, g y θ ∂ν) = ∫ y in closedBall x r, f y ∂ν :=
    integral_closedBall_rotate ν x r f (z := circleMap 0 1 θ) (by simp [norm_circleMap_zero])
  rw [avg]
  refine ⟨int.integral_prod_left.const_mul _, ?_⟩
  rw [integral_const_mul, integral_integral_swap int]
  simp only [eq, setIntegral_const, volume_real_Icc, sub_zero, max_eq_left pos.le, smul_eq_mul,
    inv_mul_cancel_left₀ pos.ne']

/-- A common lower bound on all complex circle means about x is also a
lower bound on the ball mean. The unnormalized statement includes null balls. -/
theorem mul_measureReal_closedBall_le_integral_of_circleAverage
    (hf : ContinuousOn f (closedBall x r))
    (h : ∀ y ∈ closedBall x r, a ≤ circleAverage (fun t : ℂ => f (x + t • (y - x))) 0 1) :
    a * ν.real (closedBall x r) ≤ ∫ y in closedBall x r, f y ∂ν := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  obtain ⟨hi, eq⟩ := integral_circleAverage_closedBall ν hf
  rw [← eq, mul_comm, ← smul_eq_mul, ← setIntegral_const]
  exact setIntegral_mono_on (integrableOn_const (isCompact_closedBall x r).measure_lt_top.ne)
    hi measurableSet_closedBall h

end Kahler
