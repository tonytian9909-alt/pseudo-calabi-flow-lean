module

public import KahlerExtension.OhsawaTakegoshi.Flag
public import KahlerExtension.OhsawaTakegoshi.RegularSolver
public import Mathlib.Analysis.Analytic.Basic
import KahlerExtension.OhsawaTakegoshi.NormalSolver
import KahlerExtension.OhsawaTakegoshi.ReduceRegular
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-! # Weighted point extension from hyperplane extension

The affine section through the prescribed point has dimension zero and
volume one. Applying the hyperplane estimate along a flag costs exactly
one factor per complex dimension.
-/

@[expose] public section
namespace Kahler
open KahlerExtension MeasureTheory Module Set
open scoped ENNReal NNReal

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  {D : Set E} {Φ : E → ℝ} {q : E}

/-- A uniform hyperplane bound gives a point bound on the same diameter scale.
The weight is real-valued, so the estimate gives a finite ordinary integral. -/
theorem pointExtension_of_hyperplane {d : ℝ} {C : ℝ≥0} (ext : HasHyperplaneExtension.{u} d C)
    (hD : IsPseudoconvex D) (hb : Bornology.IsBounded D) (hd : Metric.diam D ≤ d)
    (hc : ContinuousOn Φ D) (hΦ : IsPSHOn (fun z => (Φ z : EReal)) D) (hq : q ∈ D) :
    ∃ g : E → ℂ, AnalyticOnNhd ℂ g D ∧ g q = 1 ∧
      let F z := ‖g z‖ ^ 2 * Real.exp (-Φ z)
      IntegrableOn F D (complexVolume E) ∧
        (∫ z in D, F z ∂complexVolume E) ≤ (C : ℝ) ^ finrank ℂ E * Real.exp (-Φ q) := by
  let S := (⊥ : Submodule ℂ E)
  let ι := sectionMap q S.subtypeₗᵢ
  have atPoint (s : S) : ι s = q := by
    rw [Subsingleton.elim s 0]
    simp [ι, sectionMap]
  have pre : ι ⁻¹' D = univ :=
    eq_univ_of_forall fun s => show ι s ∈ D by rwa [atPoint]
  have mass : weightedIntegral (complexVolume S) (ι ⁻¹' D) (fun _ => 1)
      ((fun z => (Φ z : EReal)) ∘ ι) = ENNReal.ofReal (Real.exp (-Φ q)) := by
    simp only [weightedIntegral, pre, Function.comp_apply, atPoint, weightedDensity_coe,
      norm_one, one_pow, one_mul, Measure.restrict_univ, lintegral_const, complexVolume_point, mul_one]
  have dim : finrank ℂ S + finrank ℂ E = finrank ℂ E := by simp [S]
  have estimate := ext.flag (finrank ℂ E) dim D hD hb hd q S.subtypeₗᵢ _ hΦ
  obtain ⟨g,hg,value,bound⟩ := estimate _ (differentiableOn_const 1)
    (mass.trans_lt ENNReal.ofReal_lt_top)
  have gq : g q = 1 := by
    have h : g (ι 0) = 1 := value (show 0 ∈ ι ⁻¹' D by simp [pre])
    rwa [atPoint] at h
  refine ⟨g,hg.analyticOnNhd_of_finiteDimensional hD.isOpen,gq,?_⟩
  let F z := ‖g z‖ ^ 2 * Real.exp (-Φ z)
  have cap : (∫⁻ z in D, ENNReal.ofReal (F z) ∂complexVolume E) ≤
      ENNReal.ofReal ((C : ℝ) ^ finrank ℂ E * Real.exp (-Φ q)) := by
    rw [ENNReal.ofReal_mul (pow_nonneg C.coe_nonneg _), ← NNReal.coe_pow,
      ENNReal.ofReal_coe_nnreal, ← mass]
    simpa only [weightedIntegral, weightedDensity_coe, F] using bound
  have nonneg : 0 ≤ᵐ[(complexVolume E).restrict D] F :=
    Filter.Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have cont : ContinuousOn F D := (hg.continuousOn.norm.pow 2).mul hc.neg.rexp
  have int : IntegrableOn F D (complexVolume E) :=
    ⟨cont.aestronglyMeasurable hD.isOpen.measurableSet,
      (hasFiniteIntegral_iff_ofReal nonneg).mpr (cap.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨int,(ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (pow_nonneg C.coe_nonneg _) (Real.exp_pos _).le)).mp
      ((ofReal_integral_eq_lintegral_ofReal int nonneg).trans_le cap)⟩

/-- The unit-diameter Ohsawa–Takegoshi estimate at a point. -/
theorem pointExtension_unit (hD : IsPseudoconvex D) (hb : Bornology.IsBounded D)
    (hd : Metric.diam D ≤ 1) (hc : ContinuousOn Φ D)
    (hΦ : IsPSHOn (fun z => (Φ z : EReal)) D) (hq : q ∈ D) :
    ∃ g : E → ℂ, AnalyticOnNhd ℂ g D ∧ g q = 1 ∧
      let F z := ‖g z‖ ^ 2 * Real.exp (-Φ z)
      IntegrableOn F D (complexVolume E) ∧
        (∫ z in D, F z ∂complexVolume E) ≤
          (regularHyperplaneConstant : ℝ) ^ finrank ℂ E * Real.exp (-Φ q) :=
  pointExtension_of_hyperplane hasRegularHyperplaneExtension_one.all_open hD hb hd hc hΦ hq

end Kahler
