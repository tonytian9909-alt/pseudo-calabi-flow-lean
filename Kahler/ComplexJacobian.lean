module

public import Kahler.LocalBiholomorphism
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-! # The real Jacobian of a complex coordinate change

The real determinant equals the squared modulus of the holomorphic
determinant. This identifies the factor in metric congruence with
the absolute determinant in the real change of variables formula.
All equalities hold also at critical points.
-/

@[expose] public section
noncomputable section
namespace Kahler.ComplexCoordinates

/-- Restriction of scalars turns the complex determinant into its field norm. -/
theorem det_restrictScalars {E : Type*} [AddCommGroup E] [Module ℝ E] [Module ℂ E]
    [IsScalarTower ℝ ℂ E] (L : E →ₗ[ℂ] E) :
    (L.restrictScalars ℝ).det = Complex.normSq L.det := by
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem det_restrictScalars_continuous (L : E →L[ℂ] E) :
    (L.restrictScalars ℝ).det = Complex.normSq L.det :=
  det_restrictScalars L.toLinearMap

theorem det_fderiv_real {g : E → E} {p : E} (h : DifferentiableAt ℂ g p) :
    (fderiv ℝ g p).det = Complex.normSq (fderiv ℂ g p).det := by
  rw [h.fderiv_restrictScalars ℝ, det_restrictScalars_continuous]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℂ) → ι → ℂ} {z : ι → ℂ}

/-- A complex derivative preserves real orientation wherever it is invertible. -/
theorem real_jac_det (h : DifferentiableAt ℂ f z) :
    (fderiv ℝ f z).det = ‖(jac f z).det‖ ^ 2 := by
  rw [det_fderiv_real h, jac_det h, Complex.normSq_eq_norm_sq]

theorem abs_det_fderiv (h : DifferentiableAt ℂ f z) :
    |(fderiv ℝ f z).det| = ‖(jac f z).det‖ ^ 2 := by
  rw [real_jac_det h, abs_of_nonneg (sq_nonneg _)]

open Matrix ComplexHessian

/-- Metric congruence gives precisely the real change of variables factor. -/
theorem density_congruence (h : DifferentiableAt ℂ f z) (G : Matrix ι ι ℂ) :
    (jac f z * G * (jac f z)ᴴ).det.re = |(fderiv ℝ f z).det| * G.det.re := by
  rw [MatrixCalculus.det_congruence, Complex.re_ofReal_mul, abs_det_fderiv h]

/-- Coordinate density of a pulled-back local potential. -/
theorem density_pullback (hf : ContDiffAt ℂ 2 f z) {b : (ι → ℂ) → ℂ}
    (hb : ContDiffAt ℝ 2 b (f z)) :
    (gram X Y (b ∘ f) z).det.re =
      |(fderiv ℝ f z).det| * (gram X Y b (f z)).det.re := by
  rw [(hol hf).hessian hb, hol_jac]
  exact density_congruence (hf.differentiableAt (by norm_num)) _

open MeasureTheory Set

/-- Push forward a volume density under an injective holomorphic change of chart.
No extension of the densities or the change of chart outside their domains
is required to be measurable. -/
theorem map_density_jac (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    {U : Set (ι → ℂ)} (hU : MeasurableSet U) (hf : ∀ x ∈ U, DifferentiableAt ℂ f x)
    (hi : InjOn f U) {a b : (ι → ℂ) → ℝ}
    (he : ∀ x ∈ U, a x = ‖(jac f x).det‖ ^ 2 * b (f x)) :
    ((ν.restrict U).withDensity (fun x => ENNReal.ofReal (a x))).map f =
      (ν.restrict (f '' U)).withDensity (fun y => ENNReal.ofReal (b y)) := by
  have hc : ContinuousOn f U := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hm := hc.aemeasurable (μ := ν) hU
  ext s hs
  have hp := hm.nullMeasurableSet_preimage hs
  have ht : MeasurableSet (f ⁻¹' s ∩ U) := by
    rw [inter_comm, ← Subtype.image_preimage_coe]
    exact (MeasurableEmbedding.subtypeVal hU).measurableSet_image.mpr
      ((continuousOn_iff_continuous_domRestrict.mp hc).measurable hs)
  rw [Measure.map_apply_of_aemeasurable (hm.mono_ac (withDensity_absolutelyContinuous _ _)) hs,
    withDensity_apply₀ _ hp, Measure.restrict_restrict₀ hp, withDensity_apply _ hs,
    Measure.restrict_restrict hs, ← image_preimage_inter]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul ν ht
    (f' := fderiv ℝ f) (fun x hx => ((hf x hx.2).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt)
    (hi.mono inter_subset_right)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem ht] with x hx
  rw [he x hx.2, ENNReal.ofReal_mul (sq_nonneg _), abs_det_fderiv (hf x hx.2)]

end Kahler.ComplexCoordinates
