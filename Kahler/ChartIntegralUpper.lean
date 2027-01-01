module

public import Kahler.ChartAreaUpper
public import Kahler.VolumeUnits
import Mathlib.Tactic.FieldSimp

/-! # From coordinate integrals to normalized geometric integrals

The region on the manifold may be strictly smaller than the chart
image. Only an upper determinant bound on the chart region is needed.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Measure Set

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {a : ComplexCover ι κ X} (b : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

/-- On a compact chart region an upper bound D for the determinant
costs D divided by the total volume in the same Haar units. -/
theorem probability_integral_le_chart {i : κ} {Ω : Set (ι → ℂ)}
    (hΩ : IsCompact Ω) (sub : Ω ⊆ (a.e i).source)
    {D : ℝ} (hD : 0 ≤ D) (upper : ∀ z ∈ Ω, b.density i z ≤ D)
    {U : Set X} (hu : MeasurableSet U) (inside : U ⊆ a.e i '' Ω)
    {f : X → ℝ} (hf : Continuous f) (nn : ∀ x, 0 ≤ f x) :
    (∫ x in U, f x ∂b.probability ν) ≤ D / b.referenceMass ν *
      ∫ y in Ω, f (a.e i y) ∂ν := by
  let : Nonempty X := ⟨a.e i 0⟩
  have target : U ⊆ (a.e i).target := inside.trans (image_subset_iff.mpr
    fun _ hz => (a.e i).map_source (sub hz))
  have dom : (b.volume ν).restrict U ≤ ENNReal.ofReal D • (ν.restrict Ω).map (a.e i) := by
    rw [← restrict_restrict_of_subset target, b.volume_chart]
    refine Measure.le_iff.mpr fun s hs => ?_
    rw [restrict_apply hs, _root_.smul_apply, smul_eq_mul]
    exact (chartMeasure_le_area ν _ hΩ.measurableSet sub upper (hs.inter hu)
      (inter_subset_right.trans inside)).trans
        (mul_le_mul_right (measure_mono inter_subset_left) _)
  have meas := ((a.e i).continuousOn.mono sub).aemeasurable (μ := ν) hΩ.measurableSet
  have int : Integrable f ((ν.restrict Ω).map (a.e i)) :=
    (integrable_map_measure hf.aestronglyMeasurable meas).mpr
      ((hf.comp_continuousOn ((a.e i).continuousOn.mono sub)).integrableOn_compact hΩ)
  have cmp := integral_mono_measure dom (Filter.Eventually.of_forall nn)
    (int.smul_measure ENNReal.ofReal_ne_top)
  rw [integral_smul_measure, ENNReal.toReal_ofReal hD, smul_eq_mul,
    integral_map meas int.aestronglyMeasurable, ← b.inVolumeUnits_probability ν,
    inVolumeUnits, restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (b.referenceMass_pos ν).le, smul_eq_mul] at cmp
  rw [div_mul_eq_mul_div, le_div_iff₀ (b.referenceMass_pos ν), mul_comm]
  exact cmp

end Kahler.ComplexCover.Potential
