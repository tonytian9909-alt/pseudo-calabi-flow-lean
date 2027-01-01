module

public import Kahler.Pluripotential.ContactRebase
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Geometric mass and probability normalization

A ratio of determinant densities does not encode the volume of the
reference class. Restore that volume before applying a result stated
for forms of unit top self-intersection.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M] [Fintype κ]
  [MeasurableSpace M] [BorelSpace M] {a : ComplexCover ι κ M}
  (b : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

def referenceMass := (b.volume ν).real univ
def inVolumeUnits (μ : Measure M) := ENNReal.ofReal (b.referenceMass ν) • μ

instance finite_inVolumeUnits (μ : Measure M) [IsFiniteMeasure μ] :
    IsFiniteMeasure (b.inVolumeUnits ν μ) :=
  ⟨by
    rw [inVolumeUnits, smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

theorem inVolumeUnits_real (μ : Measure M) (s : Set M) :
    (b.inVolumeUnits ν μ).real s = b.referenceMass ν * μ.real s := by
  rw [inVolumeUnits, measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (show 0 ≤ b.referenceMass ν from measureReal_nonneg)]
  rfl

theorem integral_inVolumeUnits (μ : Measure M) (f : M → ℝ) :
    (∫ x, f x ∂b.inVolumeUnits ν μ) = b.referenceMass ν * ∫ x, f x ∂μ := by
  rw [inVolumeUnits, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (show 0 ≤ b.referenceMass ν from measureReal_nonneg)]

theorem inVolumeUnits_smul (r : ENNReal) (μ : Measure M) :
    b.inVolumeUnits ν (r • μ) = r • b.inVolumeUnits ν μ :=
  smul_comm _ _ _

variable [CompactSpace M] [Nonempty M]

theorem referenceMass_pos : 0 < b.referenceMass ν := by
  let := b.volume_finite ν
  let := b.volume_open_pos ν
  exact ENNReal.toReal_pos (isOpen_univ.measure_ne_zero _ univ_nonempty) (measure_ne_top _ _)

theorem inVolumeUnits_probability : b.inVolumeUnits ν (b.probability ν) = b.volume ν := by
  let := b.volume_finite ν
  let := b.volume_open_pos ν
  rw [inVolumeUnits, referenceMass, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
    probability, smul_smul, ENNReal.mul_inv_cancel (isOpen_univ.measure_ne_zero _ univ_nonempty)
      (measure_ne_top _ _), one_smul]

theorem inVolumeUnits_formVolume (θ : κ → (ι → ℂ) → Matrix ι ι ℂ) :
    b.inVolumeUnits ν (b.formVolume ν θ univ) =
      (b.volume ν).withDensity fun x => ENNReal.ofReal (b.detRatio θ x) := by
  rw [formVolume, Measure.restrict_univ, inVolumeUnits, ← withDensity_smul_measure]
  exact congrArg (fun μ : Measure M => μ.withDensity fun x => ENNReal.ofReal (b.detRatio θ x))
    (b.inVolumeUnits_probability ν)

end Kahler.ComplexCover.Potential
