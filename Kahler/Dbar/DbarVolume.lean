module

public import Kahler.Dbar.DbarEstimate
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Coordinate volume in the weighted ∂̄ estimate

Changing the normalization of Haar measure scales both test pairings
and both energies by the same factor. The weak solution and the
curvature constant are unchanged.
-/
@[expose] public section
namespace Kahler
open MeasureTheory
open scoped NNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ν : Measure (ι → ℂ)} {U : Set (ι → ℂ)} {G : (ι → ℂ) → ι → ℂ}

private theorem local_smul {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {S : Set X} {f : X → ℂ} (hf : LocallyIntegrableOn f S μ)
    (c : ℝ≥0) : LocallyIntegrableOn f S (c • μ) := by
  intro x hx
  obtain ⟨V,hV,hi⟩ := hf x hx
  refine ⟨V,hV,?_⟩
  rw [IntegrableOn, Measure.restrict_smul]
  exact Integrable.smul_measure_nnreal hi

theorem DbarClosed.smul (h : DbarClosed ν U G) (c : ℝ≥0) :
    DbarClosed (c • ν) U G := by
  intro j k ψ smooth compact sub
  rw [Measure.restrict_smul, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    h j k ψ smooth compact sub]

theorem HasWeakDbar.smul {u : (ι → ℂ) → ℂ} (h : HasWeakDbar ν U u G) (c : ℝ≥0) :
    HasWeakDbar (c • ν) U u G := by
  refine ⟨local_smul h.1 c, fun j => local_smul (h.2.1 j) c, ?_⟩
  intro j ψ smooth compact sub
  rw [Measure.restrict_smul, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    h.2.2 j ψ smooth compact sub, smul_neg]

theorem hermitianVolume_smul {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (S : Set X) (A : X → Matrix ι ι ℂ) (c : ℝ≥0) :
    hermitianVolume (c • μ) S A = c • hermitianVolume μ S A := by
  rw [hermitianVolume, hermitianVolume, weightMeasure, weightMeasure, Measure.restrict_smul]
  exact withDensity_smul_measure (c : ENNReal) _

/-- Scale both the distribution and the energy by the same positive factor. -/
theorem DbarBound.smul {μ : Measure (ι → ℂ)} {P Ψ : (ι → ℂ) → ℝ} {δ : ℝ}
    (solve : DbarBound ν μ U P Ψ δ) {c : ℝ≥0} (hc : 0 < c) :
    DbarBound (c • ν) (c • μ) U P Ψ δ := by
  intro G localG closed int
  have undo : c⁻¹ • (c • ν) = ν := inv_smul_smul₀ hc.ne' _
  have gi (j : ι) : LocallyIntegrableOn (fun y => G y j) U ν := by
    simpa only [undo] using local_smul (localG j) c⁻¹
  have cl : DbarClosed ν U G := by simpa only [undo] using closed.smul c⁻¹
  have data := (integrable_smul_measure (ENNReal.coe_ne_zero.mpr hc.ne')
    ENNReal.coe_ne_top).mp int
  obtain ⟨u,hu,iu,le⟩ := solve G gi cl data
  refine ⟨u,hu.smul c,iu.smul_measure_nnreal,?_⟩
  rw [integral_smul_nnreal_measure, integral_smul_nnreal_measure, NNReal.smul_def,
    NNReal.smul_def, smul_eq_mul, smul_eq_mul, mul_left_comm (1 / δ)]
  exact mul_le_mul_of_nonneg_left le c.coe_nonneg

variable [ν.IsAddHaarMeasure]

/-- Transport a single weight, including a singular one, between chart volumes. -/
theorem DbarBound.changeHaar {A : (ι → ℂ) → Matrix ι ι ℂ}
    {P Ψ : (ι → ℂ) → ℝ} {δ : ℝ}
    (solve : DbarBound ν (hermitianVolume ν U A) U P Ψ δ)
    (μ : Measure (ι → ℂ)) [μ.IsAddHaarMeasure] :
    DbarBound μ (hermitianVolume μ U A) U P Ψ δ := by
  rw [Measure.isAddLeftInvariant_eq_smul μ ν, hermitianVolume_smul]
  exact solve.smul (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ ν)

/-- The estimate is invariant under positive rescaling of the coordinate volume. -/
theorem DbarL2.smul (solve : DbarL2 ν) {c : ℝ≥0} (hc : 0 < c) : DbarL2 (c • ν) := by
  intro _ hn U domain P smooth A pos δ hd Ψ reg curv
  rw [hermitianVolume_smul]
  exact (solve inferInstance hn U domain P smooth pos δ hd Ψ reg curv).smul hc

/-- A single Haar normalization suffices for every choice of chart volume. -/
theorem DbarL2.changeHaar (solve : DbarL2 ν) (μ : Measure (ι → ℂ)) [μ.IsAddHaarMeasure] :
    DbarL2 μ := by
  rw [Measure.isAddLeftInvariant_eq_smul μ ν]
  exact solve.smul (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ ν)

end Kahler
