module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Integration against the exponential of a log density -/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {ν : Measure X}

/-- Change of volume for a log density. No probability normalization is needed. -/
theorem integral_exp_density [OpensMeasurableSpace X] {F : X → ℝ} (hF : Continuous F)
    (g : X → ℝ) :
    (∫ x, g x ∂(ν.withDensity fun x => ENNReal.ofReal (Real.exp (F x)))) =
      ∫ x, Real.exp (F x) * g x ∂ν := by
  rw [integral_withDensity_eq_integral_toReal_smul
    hF.rexp.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

theorem integral_exp_density_inv [OpensMeasurableSpace X] {F : X → ℝ} (hF : Continuous F)
    (g : X → ℝ) :
    (∫ x, g x ∂ν) = ∫ x, Real.exp (-F x) * g x
      ∂(ν.withDensity fun x => ENNReal.ofReal (Real.exp (F x))) := by
  rw [integral_exp_density hF]
  simp only [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

variable {μ : Measure X} {F : X → ℝ} {s : Set X}

theorem exp_density_inv [OpensMeasurableSpace X] (hF : Continuous F)
    (hμ : μ = ν.withDensity (fun x => ENNReal.ofReal (Real.exp (F x)))) :
    ν = μ.withDensity (fun x => ENNReal.ofReal (Real.exp (-F x))) := by
  change ν = μ.withDensity (fun x => ENNReal.ofReal (Real.exp ((-F) x)))
  rw [hμ, ← withDensity_mul ν hF.rexp.measurable.ennreal_ofReal
    hF.neg.rexp.measurable.ennreal_ofReal]
  refine (withDensity_one (μ := ν)).symm.trans (congrArg ν.withDensity ?_)
  funext x
  simp only [Pi.one_apply, Pi.mul_apply, Pi.neg_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]

/-- Integrating one against the restricted measure gives the mass of s. -/
theorem measureReal_exp_density [OpensMeasurableSpace X] (hF : Continuous F)
    (hμ : μ = ν.withDensity (fun x => ENNReal.ofReal (Real.exp (F x))))
    (hs : MeasurableSet s) : μ.real s = ∫ x in s, Real.exp (F x) ∂ν := by
  rw [hμ, ← integral_indicator_one hs, integral_exp_density hF, ← integral_indicator hs]
  congr 1
  funext x
  by_cases hx : x ∈ s <;> simp [hx]

variable [CompactSpace X] [BorelSpace X] [IsFiniteMeasure ν]

theorem finite_exp_density (hF : Continuous F)
    (hμ : μ = ν.withDensity (fun x => ENNReal.ofReal (Real.exp (F x)))) :
    IsFiniteMeasure μ := by
  rw [hμ]
  exact isFiniteMeasure_withDensity_ofReal
    (hF.rexp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).2

theorem measureReal_exp_density_le {B : ℝ} (hF : Continuous F)
    (hμ : μ = ν.withDensity (fun x => ENNReal.ofReal (Real.exp (F x))))
    (h : ∀ x, F x ≤ B) (hs : MeasurableSet s) :
    μ.real s ≤ ν.real s * Real.exp B := by
  rw [measureReal_exp_density hF hμ hs, ← smul_eq_mul, ← setIntegral_const]
  exact setIntegral_mono
    (hF.rexp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
    (integrable_const _).integrableOn (fun x => Real.exp_le_exp.mpr (h x))

theorem volume_exp_density_le {B : ℝ} (hF : Continuous F)
    (hμ : μ = ν.withDensity (fun x => ENNReal.ofReal (Real.exp (F x))))
    (h : ∀ x, F x ≤ B) : μ.real Set.univ ≤ ν.real Set.univ * Real.exp B :=
  measureReal_exp_density_le hF hμ h .univ

end Kahler
