module

public import Kahler.PathDistance.D1Energy
import Mathlib.Probability.Moments.Variance

/-! # Mabuchi speed of an energy-normalized path

A smooth path of representatives need not have constant Aubin–Mabuchi
energy. Its projection to level zero has squared speed equal to the
variance of the original velocity in the moving probability measure.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential.DarvasPath
open MeasureTheory Set ProbabilityTheory
open scoped ContDiff

variable {I κ X : Type*} [Fintype I] [DecidableEq I] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover I κ X} {b : a.Potential} {ν : Measure (I → ℂ)} [ν.IsAddHaarMeasure]
  (p : b.DarvasPath ν)

def normalized (t : ℝ) (x : X) := p.φ t x - p.energy t

def centeredVelocity (t : ℝ) (x : X) :=
  p.velocity t x - ∫ y, p.velocity t y ∂(p.u t).probability ν

def mabuchiSpeed (t : ℝ) :=
  Real.sqrt (∫ x, p.centeredVelocity t x ^ 2 ∂(p.u t).probability ν)

def mabuchiLength := ∫ t in (0:ℝ)..1, p.mabuchiSpeed t

theorem normalized_rep {t : ℝ} (ht : t ∈ Icc 0 1) :
    let u := (p.u t).shift (p.energy t)
    b.Represents u (p.normalized t) ∧ b.aubinMabuchi ν u (p.normalized t) = 0 ∧
      u.probability ν = (p.u t).probability ν := by
  refine ⟨(p.rep t ht).shift _,?_,?_⟩
  · exact ((p.rep t ht).aubinMabuchi_shift a.cutoffs ν (p.energy t)).trans (sub_self _)
  · simp only [probability,shift_volume]

theorem normalized_deriv {t : ℝ} (ht : t ∈ Ioo 0 1) (x : X) :
    HasDerivAt (fun s => p.normalized s x) (p.centeredVelocity t x) t :=
  ((p.deriv t (Ioo_subset_Icc_self ht) x).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)).sub (p.energy_deriv ht)

theorem continuous_mabuchiSpeed : ContinuousOn p.mabuchiSpeed (Icc 0 1) := by
  have mean := b.continuous_integral_of_joint ν p.rep (fun i => (p.smooth i).of_le (by simp))
    p.continuous
  have vel : ContinuousOn (Function.uncurry p.centeredVelocity) (Icc (0:ℝ) 1 ×ˢ univ) :=
    p.continuous.sub (mean.comp continuousOn_fst fun _ hy => hy.1)
  exact (b.continuous_integral_of_joint ν p.rep (fun i => (p.smooth i).of_le (by simp))
    (f := fun t x => p.centeredVelocity t x ^ 2)
      ((vel.pow 2).congr fun _ _ => rfl)).sqrt

omit [CompactSpace X] [Nonempty X] in
theorem mabuchiLength_nonneg : 0 ≤ p.mabuchiLength :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => Real.sqrt_nonneg _

/-- Half the oscillation interval controls the normalized speed. -/
theorem mabuchiSpeed_le {t l h : ℝ} (ht : t ∈ Icc 0 1)
    (bound : ∀ x, p.velocity t x ∈ Icc l h) : p.mabuchiSpeed t ≤ (h-l)/2 := by
  have hi := (p.continuous_velocity ht).aemeasurable (μ := (p.u t).probability ν)
  have cap := variance_le_sq_of_bounded (ae_of_all _ bound) hi
  rw [variance_eq_integral hi] at cap
  obtain ⟨x⟩ := ‹Nonempty X›
  exact Real.sqrt_le_iff.mpr
    ⟨div_nonneg (sub_nonneg.mpr ((bound x).1.trans (bound x).2)) zero_le_two,cap⟩

theorem mabuchiLength_le {l h : ℝ}
    (bound : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, p.velocity t x ∈ Icc l h) :
    p.mabuchiLength ≤ (h-l)/2 := by
  have int : IntervalIntegrable p.mabuchiSpeed MeasureTheory.volume 0 1 :=
    p.continuous_mabuchiSpeed.intervalIntegrable_of_Icc zero_le_one
  simpa only [intervalIntegral.integral_const, sub_zero, one_smul, mabuchiLength] using
    intervalIntegral.integral_mono_on zero_le_one int (intervalIntegrable_const (c := (h-l)/2))
      (fun t ht => p.mabuchiSpeed_le ht (bound t ht))

end Kahler.ComplexCover.Potential.DarvasPath
