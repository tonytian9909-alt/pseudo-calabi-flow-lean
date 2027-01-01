module

public import Kahler.CoverShrink
public import Kahler.RiemannianVolume
import Kahler.ChartIntegralLimit
import Mathlib.Tactic.Choose

/-! # Bounding a global integral by coordinate integrals

The smaller chart targets cover the whole base. Each of their source
closures is compact inside the original chart, so the determinant
densities have a common upper bound independent of the integrand.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set Filter
open scoped ENNReal

/-- A finite cover may count parts of the mass more than once. -/
theorem integral_le_sum_restrict_of_cover {X κ : Type*} [MeasurableSpace X] [Fintype κ]
    {μ : Measure X} {f : X → ℝ} {U : κ → Set X} (cover : ∀ x, ∃ i, x ∈ U i)
    (hf : Integrable f μ) (nn : ∀ x, 0 ≤ f x) :
    (∫ x, f x ∂μ) ≤ ∑ i, ∫ x in U i, f x ∂μ := by
  have dom := Measure.restrict_iUnion_le (μ := μ) (s := U)
  rw [eq_univ_of_forall (fun x => mem_iUnion.mpr (cover x)), Measure.restrict_univ,
    Measure.sum_fintype] at dom
  have int (i : κ) (_ : i ∈ Finset.univ) : Integrable f (μ.restrict (U i)) :=
    hf.integrableOn
  rw [← integral_finsetSum_measure int]
  exact integral_mono_measure dom (Eventually.of_forall nn) (integrable_finsetSum_measure.mpr int)

namespace ComplexCover.Shrink
variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [TopologicalSpace X]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] {a : ComplexCover ι κ X}
  (r : a.Shrink) (b : a.Potential)

/-- When both sides use the same Haar unit, the bound can be chosen
before the unit is fixed. -/
theorem volume_integral_le_chart_sum :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure],
      ∀ f : X → ℝ, Continuous f → (∀ x, 0 ≤ f x) →
        (∫ x, f x ∂b.volume ν) ≤ C * ∑ i,
          ∫ y in closure (r.atlas.e i).source, f (a.e i y) ∂ν := by
  choose B bound using fun i => (r.compact_source i).1.bddAbove_image
    ((b.continuous_density i).mono (r.compact_source i).2)
  obtain ⟨C,le⟩ := (finite_range B).bddAbove
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  intro ν _ f cf nn
  let := b.volume_finite ν
  have int : Integrable f (b.volume ν) :=
    cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply (integral_le_sum_restrict_of_cover r.atlas.covers int nn).trans
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨compact,sub⟩ := r.compact_source i
  refine b.volume_integral_le_chart ν compact sub (r.atlas.e i).open_target.measurableSet
    ?_ (le_max_left _ _) ?_ cf nn
  · exact fun x hx => ⟨(r.atlas.e i).symm x,subset_closure ((r.atlas.e i).map_target hx),
      (r.atlas.e i).right_inv hx⟩
  · exact fun y hy => (bound i (mem_image_of_mem _ hy)).trans
      ((le (mem_range_self i)).trans (le_max_right _ _))

/-- The real volume contributes the factor 2^n for n complex coordinates. -/
theorem integral_le_chart_sum :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ f : X → ℝ, Continuous f → (∀ x, 0 ≤ f x) →
      (∫ x, f x ∂b.riemannianVolume) ≤ D * ∑ i,
        ∫ y in closure (r.atlas.e i).source, f (a.e i y) ∂MeasureTheory.volume := by
  obtain ⟨C,hC,cap⟩ := r.volume_integral_le_chart_sum b
  refine ⟨2 ^ Fintype.card ι * C,mul_nonneg (pow_nonneg zero_le_two _) hC,?_⟩
  intro f cf nn
  rw [b.riemannianVolume_eq,integral_smul_measure,ENNReal.toReal_pow,ENNReal.toReal_ofNat,
    smul_eq_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (cap MeasureTheory.volume f cf nn) (pow_nonneg zero_le_two _)

end ComplexCover.Shrink
end Kahler
