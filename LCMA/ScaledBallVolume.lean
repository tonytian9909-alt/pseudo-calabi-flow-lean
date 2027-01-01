module

public import LCMA.HeatVolume
public import Kahler.CoverEnergy
import Kahler.CoverPartition
import Kahler.Density

/-! # Outer ball volumes in the original and scaled metrics

Tian–Zheng (5.25). The fixed probability measures have density ratio
exp F because the metrics belong to a common class. The factor r⁻ⁿ
scales the moving volume after normalization to the common mass.
-/
@[expose] public section
namespace LCMA
open Kahler ComplexCover MeasureTheory

variable {ι κ X H : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [MetricSpace X]
  [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  {a : ComplexCover ι κ X} {b : a.Potential} {d : Family H X} {p : H → b.SameClass}
  {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure] {F : ℝ} {δ : H → ℝ → X → X → ℝ}

/-- The growth constant is chosen before the metric, scale and pole.
A measurable hull in the background measure suffices for the comparison. -/
theorem BallGrowth.scaled_volume (grow : BallGrowth d (b.probability ν) F δ)
    (density : ∀ h, b.ratio (p h).val = d.F h) {R : ℝ} (hR : 1 ≤ R) :
    ∃ L : ℝ, 0 < L ∧ ∀ h, (∀ x, |d.F h x| ≤ F) → ∀ r, 0 < r → r ≤ 1 → ∀ x,
      let V := (b.probability ν).real {y | δ h r x y < 1}
      let D := {y | δ h r x y < R}
      (b.probability ν).real D ≤ L * V ∧
        ((p h).val.probability ν).real D / r^(Fintype.card ι) ≤
          Real.exp F * L * V / r^(Fintype.card ι) := by
  obtain ⟨L,hl,upper⟩ := grow R hR
  refine ⟨L,hl,?_⟩
  intro h hf r hr hr₁ x V D
  have bound := upper h hf r hr hr₁ x
  refine ⟨bound,div_le_div_of_nonneg_right ?_ (pow_nonneg hr.le _)⟩
  obtain ⟨_,rep⟩ := (p h).property
  have cap : ∀ y, b.ratio (p h).val y ≤ F := by
    rw [density]
    exact fun y => (abs_le.mp (hf y)).2
  have change := measureReal_exp_density_le (b.continuous_ratio (p h).val)
    (rep.probability_ratio a.cutoffs ν) cap (measurableSet_toMeasurable (b.probability ν) D)
  have mass : (b.probability ν).real (toMeasurable (b.probability ν) D) =
      (b.probability ν).real D := by rw [measureReal_def,measure_toMeasurable,measureReal_def]
  rw [mass,mul_comm] at change
  rw [mul_assoc]
  exact (measureReal_mono (subset_toMeasurable (b.probability ν) D)).trans
    (change.trans (mul_le_mul_of_nonneg_left bound (Real.exp_pos _).le))

end LCMA
