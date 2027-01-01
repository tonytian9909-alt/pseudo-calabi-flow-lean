module

public import Kahler.WeakDifferential
public import Kahler.ChartL2Pull
import Kahler.ChartAreaUpper

/-! # Local and global Lᵖ membership on a compact complex cover

On relatively compact chart domains a positive continuous density is
bounded above and below. The chart is a measurable embedding only on
its source. In particular the reverse implication needs no separate
global measurability of a representative.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Measure Set
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}

/-- Pushforward through a partially defined chart. No values off the
source enter the measure, even for a nonmeasurable extension of f. -/
theorem memLp_map_chart_iff {V X : Type*} [TopologicalSpace V] [MeasurableSpace V]
    [BorelSpace V] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure V) (e : OpenPartialHomeomorph V X) {U : Set V} (sub : U ⊆ e.source)
    {f : X → E} :
    MemLp f p ((ν.restrict U).map e) ↔ MemLp (f ∘ e) p (ν.restrict U) := by
  have hs := e.open_source.measurableSet
  have he : MeasurableEmbedding (e ∘ (Subtype.val : e.source → V)) :=
    (MeasurableEmbedding.subtypeVal e.open_target.measurableSet).comp
      e.toHomeomorphSourceTarget.measurableEmbedding
  have ha := e.continuousOn.aemeasurable (μ := ν.restrict U) hs
  have hU : (ν.restrict U).restrict e.source = ν.restrict U := by
    rw [restrict_restrict hs, inter_eq_self_of_subset_right sub]
  rw [← map_comap_subtypeVal hs] at ha
  rw [← hU, ← map_comap_subtypeVal hs,
    ha.map_map_of_aemeasurable measurable_subtypeVal.aemeasurable, he.memLp_map_measure_iff,
    (MeasurableEmbedding.subtypeVal hs).memLp_map_measure_iff]
  rfl

namespace ComplexCover.Potential
variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {a : ComplexCover ι κ X} (b : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

/-- Only the upper density bound is used to transfer local membership
to volume on one chart image. -/
theorem memLp_image_of_chart {i : κ} {U : Set (ι → ℂ)} (op : IsOpen U)
    (sub : U ⊆ (a.e i).source) {C : ℝ} (upper : ∀ y ∈ U, b.density i y ≤ C)
    {f : X → E} (h : MemLp (f ∘ a.e i) p (ν.restrict U)) :
    MemLp f p ((b.volume ν).restrict (a.e i '' U)) := by
  have hs := ((a.e i).isOpen_image_of_subset_source op sub).measurableSet
  refine MemLp.of_measure_le_smul (ENNReal.ofReal_ne_top (r := C)) ?_
    ((memLp_map_chart_iff ν (a.e i) sub).mpr h)
  refine Measure.le_iff.mpr fun T ht => ?_
  have inc := inter_subset_right (s := T) (t := a.e i '' U)
  have target := inc.trans (image_subset_iff.mpr fun _ hy => (a.e i).map_source (sub hy))
  have cmp := chartMeasure_le_area ν _ op.measurableSet sub upper (ht.inter hs) inc
  rw [← b.volume_chart, restrict_apply (ht.inter hs), inter_eq_self_of_subset_left target] at cmp
  rw [restrict_apply ht, smul_apply, smul_eq_mul]
  exact cmp.trans (mul_le_mul_right (measure_mono inter_subset_left) _)

variable [CompactSpace X] [Nonempty X]

/-- The density constants may depend on the individual chart domain. -/
theorem memLp_iff_charts {f : X → E} :
    MemLp f p (b.probability ν) ↔
      ∀ (i : κ) (U : Set (ι → ℂ)), IsOpen U → IsCompact (closure U) →
        closure U ⊆ (a.e i).source → MemLp (f ∘ a.e i) p (ν.restrict U) := by
  constructor
  · intro h i U op hd sub
    obtain ⟨_,hc,dom⟩ := b.chart_map_le ν i op hd sub
    exact (memLp_map_chart_iff ν (a.e i) (subset_closure.trans sub)).mp
      (h.of_measure_le_smul hc dom)
  intro h
  let := b.volume_open_pos ν
  have vol : MemLp f p ((b.volume ν).restrict univ) := by
    refine isCompact_univ.induction_on (p := fun S => MemLp f p ((b.volume ν).restrict S))
      (by simp) (fun _ _ sub ht => ht.mono_measure (restrict_mono sub le_rfl))
      (fun _ _ hs ht => (hs.add_measure ht).mono_measure (restrict_union_le _ _)) ?_
    intro x _
    obtain ⟨i,hi⟩ := a.covers x
    obtain ⟨K,hK,hx,sub⟩ := exists_compact_subset (a.e i).open_source ((a.e i).map_target hi)
    have inc := interior_subset.trans sub
    have op := (a.e i).isOpen_image_of_subset_source isOpen_interior inc
    obtain ⟨C,cap⟩ := hK.exists_bound_of_continuousOn ((b.continuous_density i).mono sub)
    refine ⟨_,mem_nhdsWithin_of_mem_nhds (op.mem_nhds ⟨_,hx,(a.e i).right_inv hi⟩),
      b.memLp_image_of_chart ν isOpen_interior inc (C := C) ?_ ?_⟩
    · exact fun y hy => (le_abs_self _).trans (cap y (interior_subset hy))
    · exact h i _ isOpen_interior (hK.closure_of_subset interior_subset)
        ((closure_minimal interior_subset hK.isClosed).trans sub)
  rw [restrict_univ] at vol
  exact vol.smul_measure (ENNReal.inv_ne_top.mpr (isOpen_univ.measure_ne_zero _ univ_nonempty))

theorem memLp_of_chartW12 {f : X → ℝ} (h : a.ChartW12 ν f) :
    MemLp f 2 (b.probability ν) :=
  (b.memLp_iff_charts ν).mpr fun i U op hd sub => (h i U op hd sub).1

end ComplexCover.Potential
end Kahler
