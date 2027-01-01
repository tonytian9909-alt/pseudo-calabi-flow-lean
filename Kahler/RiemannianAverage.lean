module

public import Kahler.RiemannianVolume

/-! # Integration against the normalized Riemannian volume -/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {a : ComplexCover ι κ X} (b : a.Potential)

theorem integral_riemannianProbability (f : X → ℝ) :
    (∫ x, f x ∂b.riemannianProbability) =
      (∫ x, f x ∂b.riemannianVolume) / b.riemannianVolume.real univ := by
  rw [riemannianProbability, ProbabilityTheory.cond, Measure.restrict_univ,
    integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, measureReal_def, div_eq_inv_mul]

theorem riemannianVolume_real_pos [CompactSpace X] [Nonempty X] :
    0 < b.riemannianVolume.real univ := by
  have eq := b.integral_riemannianProbability (fun _ => 1)
  rw [integral_const, probReal_univ, one_smul] at eq
  exact lt_of_le_of_ne measureReal_nonneg fun h => by
    rw [← h, div_zero] at eq
    exact one_ne_zero eq

end Kahler.ComplexCover.Potential
