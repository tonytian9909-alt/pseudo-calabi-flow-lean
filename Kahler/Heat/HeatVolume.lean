module

public import Kahler.CompletedCharts

/-! # The volume used by the real heat semigroup

Grigor'yan §1.6, Theorem 1.7. The measurable sets of the completed
volume are given by local Lebesgue measurability. The chart formula
uses completed measures on both sides and specifies the volume uniquely.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Measure Set

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  [MeasurableSpace X] [BorelSpace X] {a : ComplexCover ι κ X}
local notation "λ₀" => (MeasureTheory.volume : Measure (ι → ℂ))

structure IsCompletedVolume (k : a.Potential) (μ : Measure X) : Prop where
  measurable : ∀ s : Set X, NullMeasurableSet s μ ↔
    ∀ i, NullMeasurableSet ((a.e i).source ∩ a.e i ⁻¹' s) λ₀
  chart : ∀ (i : κ) (s : Set X), NullMeasurableSet s μ →
    μ.completion (s ∩ (a.e i).target) =
      ∫⁻ y : NullMeasurableSpace (ι → ℂ) λ₀ in (a.e i).source ∩ a.e i ⁻¹' s,
        ENNReal.ofReal (k.realDensity i y) ∂λ₀.completion

variable [Countable κ] {k : a.Potential} {μ ν : Measure X}

theorem isCompletedVolume (k : a.Potential) : k.IsCompletedVolume k.riemannianVolume :=
  ⟨fun _ => k.nullMeasurableSet_riemannianVolume_iff,
   fun i _ => k.riemannianVolume_completion_chart_completed i⟩

omit [BorelSpace X] in
theorem IsCompletedVolume.unique (hμ : k.IsCompletedVolume μ) (hν : k.IsCompletedVolume ν) :
    μ = ν := by
  have cover : (⋃ i, (a.e i).target) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr (a.covers x)
  apply Measure.ext_of_iUnion_eq_univ cover
  intro i
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
    ← completion_apply μ, ← completion_apply ν]
  exact (hμ.chart i s hs.nullMeasurableSet).trans (hν.chart i s hs.nullMeasurableSet).symm

theorem isCompletedVolume_iff : k.IsCompletedVolume μ ↔ μ = k.riemannianVolume :=
  ⟨fun h => h.unique k.isCompletedVolume, fun eq => eq.symm ▸ k.isCompletedVolume⟩

end Kahler.ComplexCover.Potential
