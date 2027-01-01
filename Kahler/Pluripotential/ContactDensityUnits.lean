module

public import Kahler.Pluripotential.ContactLaw
public import Kahler.VolumeUnits

/-! # Contact densities under a change of reference class

Restoring the mass of each reference class cancels the determinant
ratio in the volume change. The tested form can have arbitrary sign.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M] [Fintype κ]
  [MeasurableSpace M] [BorelSpace M] {a : ComplexCover ι κ M}
  (b : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

/-- The conversion factor depends only on the background. -/
def fromVolumeUnits (μ : Measure M) : Measure M := (ENNReal.ofReal (b.referenceMass ν))⁻¹ • μ

theorem inVolumeUnits_restrict (μ : Measure M) (D : Set M) :
    (b.inVolumeUnits ν μ).restrict D = b.inVolumeUnits ν (μ.restrict D) :=
  Measure.restrict_smul _ _ _

theorem fromVolumeUnits_restrict (μ : Measure M) (D : Set M) :
    (b.fromVolumeUnits ν μ).restrict D = b.fromVolumeUnits ν (μ.restrict D) :=
  Measure.restrict_smul _ _ _

variable [CompactSpace M] [Nonempty M]

theorem inVolumeUnits_fromVolumeUnits (μ : Measure M) :
    b.inVolumeUnits ν (b.fromVolumeUnits ν μ) = μ := by
  rw [inVolumeUnits,fromVolumeUnits,smul_smul,ENNReal.mul_inv_cancel
    (ENNReal.ofReal_pos.mpr (b.referenceMass_pos ν)).ne' ENNReal.ofReal_ne_top,one_smul]

theorem fromVolumeUnits_inVolumeUnits (μ : Measure M) :
    b.fromVolumeUnits ν (b.inVolumeUnits ν μ) = μ := by
  rw [fromVolumeUnits,← b.inVolumeUnits_smul]
  exact b.inVolumeUnits_fromVolumeUnits ν μ

theorem inVolumeUnits_inj {μ η : Measure M} :
    b.inVolumeUnits ν μ = b.inVolumeUnits ν η ↔ μ = η :=
  (show Function.LeftInverse (b.fromVolumeUnits ν) (b.inVolumeUnits ν) from
    b.fromVolumeUnits_inVolumeUnits ν).injective.eq_iff

/-- Cancellation for a single set, including infinite mass. -/
theorem inVolumeUnits_apply_inj {μ η : Measure M} (D : Set M) :
    b.inVolumeUnits ν μ D = b.inVolumeUnits ν η D ↔ μ D = η D := by
  constructor
  · intro e
    have h : b.fromVolumeUnits ν (b.inVolumeUnits ν μ) D =
        b.fromVolumeUnits ν (b.inVolumeUnits ν η) D :=
      congrArg ((ENNReal.ofReal (b.referenceMass ν))⁻¹ * ·) e
    rwa [b.fromVolumeUnits_inVolumeUnits,b.fromVolumeUnits_inVolumeUnits] at h
  · exact congrArg (ENNReal.ofReal (b.referenceMass ν) * ·)

theorem fromVolumeUnits_volume : b.fromVolumeUnits ν (b.volume ν) = b.probability ν := by
  rw [← b.inVolumeUnits_probability ν,b.fromVolumeUnits_inVolumeUnits]

theorem inVolumeUnits_restrict_fromVolumeUnits (μ : Measure M) (D : Set M) :
    b.inVolumeUnits ν ((b.fromVolumeUnits ν μ).restrict D) = μ.restrict D := by
  rw [← b.inVolumeUnits_restrict,b.inVolumeUnits_fromVolumeUnits]

theorem inVolumeUnits_formVolume_on (θ : κ → (ι → ℂ) → Matrix ι ι ℂ) (D : Set M) :
    b.inVolumeUnits ν (b.formVolume ν θ D) =
      ((b.volume ν).restrict D).withDensity fun x => ENNReal.ofReal (b.detRatio θ x) := by
  rw [← b.inVolumeUnits_probability ν,b.inVolumeUnits_restrict,formVolume,
    inVolumeUnits,inVolumeUnits,withDensity_smul_measure]

/-- Only the density relating the two background volumes needs measurability. -/
theorem inVolumeUnits_formVolume_rebase (k : a.Potential)
    (θ : κ → (ι → ℂ) → Matrix ι ι ℂ) (D : Set M) :
    b.inVolumeUnits ν (b.formVolume ν θ D) = k.inVolumeUnits ν (k.formVolume ν θ D) := by
  let := b.volume_finite ν
  rw [b.inVolumeUnits_formVolume_on,k.inVolumeUnits_formVolume_on,
    b.volume_ratio ν k,restrict_withDensity']
  refine Measure.ext fun s hs => ?_
  rw [withDensity_apply _ hs,withDensity_apply _ hs,
    setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _
      (b.continuous_ratio k).rexp.measurable.ennreal_ofReal _ hs
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply lintegral_congr_ae
  exact ae_of_all _ fun x => by
    simp only [Pi.mul_apply,b.detRatio_rebase k θ x,ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- The obstacle contributes the same Hessian to both fields, so the
identity precedes any regularity or positivity test at a contact point. -/
theorem inVolumeUnits_testForm_rebase (k : a.Potential) {θ : κ → (ι → ℂ) → Matrix ι ι ℂ}
    (eq : ∀ i y, y ∈ (a.e i).source → k.metric i y = θ i y) (f : M → ℝ) (D : Set M) :
    b.inVolumeUnits ν (b.formVolume ν (a.testForm θ f) D) =
      k.inVolumeUnits ν (k.formVolume ν (a.testForm k.metric f) D) := by
  rw [b.inVolumeUnits_formVolume_rebase ν k]
  refine congrArg (k.inVolumeUnits ν) (k.formVolume_congr ν _ _ fun i y hy => ?_)
  rw [testForm,testForm,eq i y hy]

end Kahler.ComplexCover.Potential
