module

public import Kahler.SlopeDifferential
public import Kahler.SpeedDual
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Topology.Compactness.Lindelof

/-! # Almost-everywhere chart energy of a function with bounded slope

Rademacher's theorem on a countable subcover gives differentiability in
the coordinates. The energy estimate uses the original pointwise slope,
so the Lipschitz constants of the cover do not enter the bound.
-/

@[expose] public section
namespace Kahler
open Set MeasureTheory
open scoped Topology

/-- Rademacher's theorem on an open domain with only local Lipschitz control. -/
theorem ae_differentiableAt_of_locallyLipschitzOn
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (ν : Measure E) [ν.IsAddHaarMeasure] {U : Set E} {f : E → F}
    (ho : IsOpen U) (hf : LocallyLipschitzOn U f) :
    ∀ᵐ y ∂ν.restrict U, DifferentiableAt ℝ f y := by
  choose K V near lip using fun x : U => hf x.property
  have cover : U ⊆ ⋃ x : U, interior (V x) := by
    intro x hx
    apply mem_iUnion.mpr
    refine ⟨⟨x,hx⟩, mem_interior_iff_mem_nhds.mpr ?_⟩
    rw [← ho.nhdsWithin_eq hx]
    exact near ⟨x,hx⟩
  obtain ⟨I,count,sub⟩ := (HereditarilyLindelofSpace.isLindelof U).elim_countable_subcover
    (fun x => interior (V x)) (fun _ => isOpen_interior) cover
  apply ae_restrict_of_ae_restrict_of_subset sub
  rw [ae_restrict_biUnion_iff _ count]
  intro x _
  rw [ae_restrict_iff' isOpen_interior.measurableSet]
  filter_upwards [(lip x).ae_differentiableWithinAt_of_mem (μ := ν)] with y hy mem
  exact (hy (interior_subset mem)).differentiableAt (mem_interior_iff_mem_nhds.mp mem)

namespace ComplexCover.Potential

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  {a : ComplexCover ι κ X} (k : a.Potential)

/-- The estimate holds on any part of a chart, in particular on every
coordinate ball contained in its source. The factor `1/2` converts the
squared real slope to the complex gradient convention. -/
theorem slope_energy (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    {z g : X → ℝ} {l : ℝ} (hz : Continuous z) (hg : Continuous g) (nn : ∀ x, 0 ≤ g x)
    (slope : SlopeBound (fun x y => l * k.chartDistance x y) z g) (hl : 0 < l)
    {i : κ} {U : Set (ι → ℂ)} (sub : U ⊆ (a.e i).source) :
    ∀ᵐ y ∂ν.restrict U, DifferentiableAt ℝ (z ∘ a.e i) y ∧
      k.localGradientSq (z ∘ a.e i) i y ≤ (l * g (a.e i y)) ^ 2 / 2 := by
  apply ae_restrict_of_ae_restrict_of_subset sub
  have lip := k.slope_locallyLipschitzOn hz hg nn slope hl i
  filter_upwards [ae_differentiableAt_of_locallyLipschitzOn ν (a.e i).open_source lip,
    ae_restrict_mem (a.e i).open_source.measurableSet] with y hd hy
  exact ⟨hd, k.localGradientSq_le_of_speed hy hd (mul_nonneg hl.le (nn _))
    (k.slope_differential nn slope hl hy hd)⟩

end ComplexCover.Potential
end Kahler
