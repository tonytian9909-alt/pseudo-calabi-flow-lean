module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! # Agreement of volume measures on chart overlaps

Each parametrization pushes a density forward from its open source.
The transition map only needs to be differentiable on the overlap.
Use of the nonnegative integral avoids finiteness assumptions and
does not require measurable extensions of the charts or densities.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory Measure Set

variable {V M : Type*} [MeasurableSpace V] [MeasurableSpace M]

section Charts
variable [TopologicalSpace V] [TopologicalSpace M]
  (ν : Measure V) (e : OpenPartialHomeomorph V M) (a : V → ℝ)

def chartMeasure : Measure M :=
  ((ν.restrict e.source).withDensity fun y => ENNReal.ofReal (a y)).map e

variable [BorelSpace V] [BorelSpace M]

theorem chart_preimage_measurable {s : Set M} (hs : MeasurableSet s) :
    MeasurableSet (e.source ∩ e ⁻¹' s) := by
  rw [← Subtype.image_preimage_val]
  apply (MeasurableEmbedding.subtypeVal e.open_source.measurableSet).measurableSet_image.mpr
  exact e.continuousOn.domRestrict.measurable hs

theorem chartMeasure_apply {s : Set M} (hs : MeasurableSet s) :
    chartMeasure ν e a s = ∫⁻ y in e.source ∩ e ⁻¹' s, ENNReal.ofReal (a y) ∂ν := by
  have hm : AEMeasurable e (ν.restrict e.source) :=
    e.continuousOn.aemeasurable e.open_source.measurableSet
  rw [chartMeasure, Measure.map_apply_of_aemeasurable
    (hm.mono_ac (withDensity_absolutelyContinuous _ _)) hs,
    withDensity_apply₀ _ (hm.nullMeasurableSet_preimage hs),
    restrict_restrict' e.open_source.measurableSet, inter_comm]

theorem chartMeasure_restrict_target : (chartMeasure ν e a).restrict e.target = chartMeasure ν e a := by
  ext s hs
  rw [restrict_apply hs, chartMeasure_apply ν e a (hs.inter e.open_target.measurableSet),
    chartMeasure_apply ν e a hs]
  have he : e.source ∩ e ⁻¹' (s ∩ e.target) = e.source ∩ e ⁻¹' s :=
    Set.ext fun _ => ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, e.map_source h.1⟩⟩
  rw [he]

open scoped Topology

/-- A continuous density yields a measure locally finite inside the chart,
even if it becomes unbounded at the boundary of the coordinate domain. -/
theorem chartMeasure_finiteAt [IsLocallyFiniteMeasure ν] (ha : ContinuousOn a e.source)
    (x : M) (hx : x ∈ e.target) : (chartMeasure ν e a).FiniteAtFilter (𝓝 x) := by
  have hc := ha.continuousAt (e.open_source.mem_nhds (e.map_target hx))
  obtain ⟨U, ⟨⟨hU, ho⟩, hb⟩, hν⟩ := (ν.finiteAt_nhds (e.symm x)).exists_mem_basis
    ((nhds_basis_opens' (e.symm x)).restrict_subset (hc.eventually_le_const (lt_add_one _)))
  let W := e.target ∩ e.symm ⁻¹' U
  have hw : IsOpen W := e.symm.isOpen_inter_preimage ho
  refine ⟨W, hw.mem_nhds ⟨hx, show e.symm x ∈ U from mem_of_mem_nhds hU⟩, ?_⟩
  have inc : e.source ∩ e ⁻¹' W ⊆ U := by
    intro y hy
    have h : e.symm (e y) ∈ U := hy.2.2
    rwa [e.left_inv hy.1] at h
  rw [chartMeasure_apply ν e a hw.measurableSet]
  have hm := chart_preimage_measurable e hw.measurableSet
  refine lt_of_le_of_lt (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (a (e.symm x) + 1))
    ?_) ?_
  · filter_upwards [ae_restrict_mem hm] with y hy using ENNReal.ofReal_le_ofReal (hb (inc hy))
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((measure_mono inc).trans_lt hν)

end Charts

variable [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [BorelSpace V] [TopologicalSpace M] [BorelSpace M]
  (ν : Measure V) [IsAddHaarMeasure ν] (e f : OpenPartialHomeomorph V M) (a b : V → ℝ)

/-- On a common subset s of the two targets the transition map carries
the first coordinate preimage bijectively to the second one. -/
theorem chartMeasure_eq_on
    (hd : ∀ y ∈ e.source ∩ e ⁻¹' f.target, DifferentiableAt ℝ (f.symm ∘ e) y)
    (hJ : ∀ y ∈ e.source ∩ e ⁻¹' f.target,
      a y = |(fderiv ℝ (f.symm ∘ e) y).det| * b (f.symm (e y)))
    {s : Set M} (hs : MeasurableSet s) (sub : s ⊆ e.target ∩ f.target) :
    chartMeasure ν e a s = chartMeasure ν f b s := by
  let U := e.source ∩ e ⁻¹' s
  let ψ := f.symm ∘ e
  have inc : U ⊆ e.source ∩ e ⁻¹' f.target := fun _ hx => ⟨hx.1, (sub hx.2).2⟩
  have hi : InjOn ψ U := (e.trans f.symm).injOn.mono inc
  have image : ψ '' U = f.source ∩ f ⁻¹' s := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h := (sub hx.2).2
      refine ⟨f.map_target h, ?_⟩
      change f (f.symm (e x)) ∈ s
      rw [f.right_inv h]
      exact hx.2
    · rintro ⟨hy, hs'⟩
      have h := (sub hs').1
      refine ⟨e.symm (f y), ⟨e.map_target h, ?_⟩, ?_⟩
      · change e (e.symm (f y)) ∈ s
        rwa [e.right_inv h]
      · simp only [ψ, Function.comp_apply, e.right_inv h, f.left_inv hy]
  have hψ : ∀ y ∈ U, HasFDerivWithinAt ψ (fderiv ℝ ψ y) U y :=
    fun y hy => (hd y (inc hy)).hasFDerivAt.hasFDerivWithinAt
  have hu := chart_preimage_measurable e hs
  rw [chartMeasure_apply ν e a hs, chartMeasure_apply ν f b hs, ← image,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul ν hu hψ hi]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem hu] with y hy
  rw [hJ y (inc hy), ENNReal.ofReal_mul (abs_nonneg _)]
  rfl

/-- The two chart measures agree on their entire overlap. The sign of
the real Jacobian is irrelevant. -/
theorem chartMeasure_overlap
    (hd : ∀ y ∈ e.source ∩ e ⁻¹' f.target, DifferentiableAt ℝ (f.symm ∘ e) y)
    (hJ : ∀ y ∈ e.source ∩ e ⁻¹' f.target,
      a y = |(fderiv ℝ (f.symm ∘ e) y).det| * b (f.symm (e y))) :
    (chartMeasure ν e a).restrict (e.target ∩ f.target) =
      (chartMeasure ν f b).restrict (e.target ∩ f.target) := by
  ext s hs
  rw [restrict_apply hs, restrict_apply hs]
  exact chartMeasure_eq_on ν e f a b hd hJ
    (hs.inter (e.open_target.inter f.open_target).measurableSet) inter_subset_right

end Kahler
