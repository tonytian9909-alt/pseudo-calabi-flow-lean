module

public import Kahler.ChartMeasure
public import Kahler.GluedMeasure
public import Mathlib.MeasureTheory.Measure.Support

/-! # Positive volume in coordinate domains

A positive continuous density gives positive mass to every open set
meeting a chart. These local facts imply full support for a glued measure.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Measure Set
open scoped Topology

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M]

section Charts

variable {V : Type*} [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V]
  [BorelSpace M] (ν : Measure V) [ν.IsOpenPosMeasure]
  (e : OpenPartialHomeomorph V M) (a : V → ℝ)

theorem chartMeasure_pos (ha : ContinuousOn a e.source) (hp : ∀ y ∈ e.source, 0 < a y)
    {S : Set M} (hs : IsOpen S) (ne : (S ∩ e.target).Nonempty) :
    0 < chartMeasure ν e a S := by
  obtain ⟨x, hx, ht⟩ := ne
  let T := e.source ∩ e ⁻¹' S
  have ho : IsOpen T := e.isOpen_inter_preimage hs
  have hy : e.symm x ∈ T := by
    refine ⟨e.map_target ht, ?_⟩
    change e (e.symm x) ∈ S
    rwa [e.right_inv ht]
  have hm : AEMeasurable (fun y => ENNReal.ofReal (a y)) (ν.restrict T) :=
    ((ha.mono inter_subset_left).aemeasurable ho.measurableSet).ennreal_ofReal
  rw [chartMeasure_apply ν e a hs.measurableSet, pos_iff_ne_zero]
  intro hzero
  have hz := (setLIntegral_eq_zero_iff' ho.measurableSet hm).mp hzero
  apply ho.measure_ne_zero ν ⟨_, hy⟩
  refine measure_mono_null ?_ (ae_iff.mp hz)
  exact fun y hy h => (ENNReal.ofReal_pos.mpr (hp _ hy.1)).ne' (h hy)

theorem chartMeasure_support (ha : ContinuousOn a e.source) (hp : ∀ y ∈ e.source, 0 < a y) :
    e.target ⊆ (chartMeasure ν e a).support := by
  intro x hx
  apply (mem_support_iff_forall x).mpr
  intro S hs
  obtain ⟨W, hW, ho, hw⟩ := mem_nhds_iff.mp hs
  exact (chartMeasure_pos ν e a ha hp ho ⟨x, hw, hx⟩).trans_le (measure_mono hW)

end Charts

/-- Local positivity descends along any open cover, with no countability requirement. -/
theorem GluedMeasure.Agrees.openPos {κ : Type*} {R : κ → Set M}
    {μ : κ → Measure M} {m : Measure M} (h : GluedMeasure.Agrees R μ m)
    (cover : ∀ x, ∃ i, x ∈ R i) (ho : ∀ i, IsOpen (R i))
    (hp : ∀ i, ∀ {S : Set M}, IsOpen S → (S ∩ R i).Nonempty → 0 < μ i S) :
    m.IsOpenPosMeasure := by
  constructor
  rintro S hs ⟨x, hx⟩
  obtain ⟨i, hi⟩ := cover x
  have hpos := hp i (hs.inter (ho i)) ⟨x, ⟨hx, hi⟩, hi⟩
  rw [← h.apply i inter_subset_right] at hpos
  exact (hpos.trans_le (measure_mono inter_subset_left)).ne'

end Kahler
