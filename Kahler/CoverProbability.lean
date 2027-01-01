module

public import Kahler.CoverMass

/-! # Probability volumes in a fixed Kähler class

The total-mass identity ensures that normalizing both metrics preserves
the log volume ratio exactly. Nonemptiness enters at normalization.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Set MeasureTheory Measure
open scoped ENNReal

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M] [Fintype κ]
  [MeasurableSpace M] [BorelSpace M] {a : ComplexCover ι κ M}
  (b : a.Potential)

section
variable (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

def probability : Measure M := (b.volume ν univ)⁻¹ • b.volume ν

variable [CompactSpace M]

instance probability_open : (b.probability ν).IsOpenPosMeasure := by
  let := b.volume_finite ν
  let := b.volume_open_pos ν
  exact isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))

instance probability_one [Nonempty M] : IsProbabilityMeasure (b.probability ν) := by
  let := b.volume_finite ν
  let := b.volume_open_pos ν
  refine ⟨?_⟩
  rw [probability, smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (isOpen_univ.measure_ne_zero _ univ_nonempty) (measure_ne_top _ _)

end

variable [CompactSpace M] {b} {u : a.Potential} {φ : M → ℝ} (h : b.Represents u φ) (w : a.Partition)
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
include h w

theorem Represents.probability_ratio :
    u.probability ν = (b.probability ν).withDensity
      (fun x => ENNReal.ofReal (Real.exp (b.ratio u x))) := by
  rw [probability, probability, ← h.mass w ν, b.volume_ratio ν u, withDensity_smul_measure]

theorem Represents.normalized [Nonempty M] :
    (∫ x, Real.exp (b.ratio u x) ∂b.probability ν) = 1 := by
  have hv := measureReal_exp_density (b.continuous_ratio u)
    (h.probability_ratio w ν) MeasurableSet.univ
  rw [setIntegral_univ, probReal_univ] at hv
  exact hv.symm

end Kahler.ComplexCover.Potential
