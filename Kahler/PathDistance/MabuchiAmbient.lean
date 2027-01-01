module

public import Kahler.PathDistance.MabuchiLevel
public import Kahler.PathDistance.D1Reparam
import Mathlib.Probability.Moments.Variance

/-! # L² length before and after the energy projection

On a probability space both the L¹ norm and the standard deviation are
bounded by the L² norm. The first inequality compares the two ambient
path metrics. The second shows that projecting to energy zero does not
increase L² length. No comparison of L¹ with the *centered* speed is
valid for arbitrary paths.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential.DarvasPath
open MeasureTheory Set ProbabilityTheory

variable {I κ X : Type*} [Fintype I] [DecidableEq I] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover I κ X} {b : a.Potential} {ν : Measure (I → ℂ)} [ν.IsAddHaarMeasure]
  (p : b.DarvasPath ν)

def ambientSpeed (t : ℝ) :=
  Real.sqrt (∫ x, p.velocity t x ^ 2 ∂(p.u t).probability ν)

def ambientLength := ∫ t in (0:ℝ)..1, p.ambientSpeed t

theorem continuous_ambientSpeed : ContinuousOn p.ambientSpeed (Icc 0 1) :=
  (b.continuous_integral_of_joint ν p.rep (fun i => (p.smooth i).of_le (by simp))
    (f := fun t x => p.velocity t x ^ 2)
    ((p.continuous.pow 2).congr fun _ _ => rfl)).sqrt

theorem ambient_integrable :
    IntervalIntegrable p.ambientSpeed MeasureTheory.volume 0 1 :=
  p.continuous_ambientSpeed.intervalIntegrable_of_Icc zero_le_one

theorem tangentNorm_le_ambientSpeed {t : ℝ} (ht : t ∈ Icc 0 1) :
    p.tangentNorm t ≤ p.ambientSpeed t := by
  have mem : MemLp (fun x => |p.velocity t x|) 2 ((p.u t).probability ν) :=
    (p.continuous_velocity ht).abs.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have pos := variance_nonneg (X := fun x => |p.velocity t x|) (μ := (p.u t).probability ν)
  rw [variance_eq_sub mem] at pos
  simp only [Pi.pow_def, sq_abs] at pos
  exact Real.le_sqrt_of_sq_le (sub_nonneg.mp pos)

theorem length_le_ambientLength : p.length ≤ p.ambientLength :=
  intervalIntegral.integral_mono_on zero_le_one p.integrable p.ambient_integrable
    fun _ ht => p.tangentNorm_le_ambientSpeed ht

theorem mabuchiSpeed_le_ambientSpeed {t : ℝ} (ht : t ∈ Icc 0 1) :
    p.mabuchiSpeed t ≤ p.ambientSpeed t := by
  have mem := (p.continuous_velocity ht).aestronglyMeasurable (μ := (p.u t).probability ν)
  have cmp := variance_le_expectation_sq mem
  rw [variance_eq_integral mem.aemeasurable] at cmp
  exact Real.sqrt_le_sqrt cmp

theorem mabuchiLength_le_ambientLength : p.mabuchiLength ≤ p.ambientLength :=
  intervalIntegral.integral_mono_on zero_le_one
    (p.continuous_mabuchiSpeed.intervalIntegrable_of_Icc zero_le_one)
    p.ambient_integrable fun _ ht => p.mabuchiSpeed_le_ambientSpeed ht

theorem LevelZero.length_eq {p : b.DarvasPath ν} (hp : p.LevelZero) :
    p.mabuchiLength = p.ambientLength := by
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro t ht
  rw [mabuchiSpeed,ambientSpeed,hp.centered_eq ht]

end Kahler.ComplexCover.Potential.DarvasPath
