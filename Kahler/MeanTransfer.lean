module

public import Kahler.Pluripotential.ContactMeasure

/-! # Transferring a local integral between comparable finite measures -/
@[expose] public section
namespace Kahler
open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] {U s : Set X} {C L : ℝ} {f : X → ℝ}

/-- It suffices to compare real masses of measurable subsets of the integration set. -/
theorem restrict_le_smul_of_real (hc : 0 ≤ C) (hs : MeasurableSet s)
    (cmp : ∀ t, MeasurableSet t → t ⊆ s → μ.real t ≤ C * ν.real t) :
    μ.restrict s ≤ ENNReal.ofReal C • ν.restrict s := by
  refine Measure.le_iff.mpr fun t ht => ?_
  have h := ENNReal.ofReal_le_ofReal (cmp _ (ht.inter hs) inter_subset_right)
  rw [ENNReal.ofReal_mul hc,ofReal_measureReal,ofReal_measureReal] at h
  rwa [_root_.smul_apply,smul_eq_mul,Measure.restrict_apply ht,Measure.restrict_apply ht]

/-- The reverse bound only transfers integrability. The numerical estimate
retains the local comparison constant alone. -/
theorem integral_local_transfer (hc : 0 < C) (hl : 0 < L)
    (cmp : ∀ t, MeasurableSet t → t ⊆ U → μ.real t ≤ C * ν.real t)
    (rev : ∀ t, MeasurableSet t → ν.real t ≤ L * μ.real t)
    (hs : MeasurableSet s) (sub : s ⊆ U) (pos : ∀ x, 0 ≤ f x) (int : IntegrableOn f s μ) :
    IntegrableOn f s ν ∧ (∫ x in s, f x ∂μ) ≤ C * ∫ x in s, f x ∂ν := by
  have backward := restrict_le_smul_of_real hl.le hs (fun t ht _ => rev t ht)
  have forward := restrict_le_smul_of_real hc.le hs (fun t ht h => cmp t ht (h.trans sub))
  have hi : IntegrableOn f s ν :=
    (Integrable.smul_measure int ENNReal.ofReal_ne_top).mono_measure backward
  exact ⟨hi,Contact.integral_restrict_le hc.le forward pos hi⟩

end Kahler
