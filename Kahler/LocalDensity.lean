module

public import Kahler.Density

/-! # Local integrals for comparable volume forms -/
@[expose] public section
namespace Kahler
open MeasureTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X] [BorelSpace X]
  {ν μ : Measure X} [IsFiniteMeasure ν] {s : Set X} {F : X → ℝ}

/-- Only a one-sided bound on the log density on the integration set is needed. -/
theorem setIntegral_exp_density_le {B : ℝ} {g : X → ℝ} (hF : Continuous F)
    (hμ : μ = ν.withDensity (fun x => ENNReal.ofReal (Real.exp (F x))))
    (hs : MeasurableSet s) (h : ∀ x ∈ s, F x ≤ B)
    (hg : Continuous g) (hp : ∀ x ∈ s, 0 ≤ g x) :
    (∫ x in s, g x ∂μ) ≤ Real.exp B * ∫ x in s, g x ∂ν := by
  rw [hμ, setIntegral_withDensity_eq_setIntegral_toReal_smul
    hF.rexp.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) g hs,
    ← integral_const_mul]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  exact setIntegral_mono_on
    ((hF.rexp.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
    ((continuous_const.mul hg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn hs fun x hx =>
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (h x hx)) (hp x hx)

end Kahler
