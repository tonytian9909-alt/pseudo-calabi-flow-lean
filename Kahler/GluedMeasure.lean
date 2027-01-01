module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-! # Gluing measures in coordinate domains

Only the restrictions of each measure to its own domain matter. The
countable construction uses a disjoint refinement. Uniqueness removes
the dependence on the enumeration and handles overlaps of infinite mass.
-/
@[expose] public section
noncomputable section
namespace Kahler.GluedMeasure
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {M κ : Type*} [MeasurableSpace M] {R : κ → Set M} {μ : κ → Measure M}
  {ν ν' : Measure M}

/-- The two coordinate expressions give the same measure on every overlap. -/
def Compatible (R : κ → Set M) (μ : κ → Measure M) : Prop :=
  ∀ i j, (μ i).restrict (R i ∩ R j) = (μ j).restrict (R i ∩ R j)

/-- The global measure has the specified coordinate restrictions. -/
def Agrees (R : κ → Set M) (μ : κ → Measure M) (ν : Measure M) : Prop :=
  ∀ i, ν.restrict (R i) = (μ i).restrict (R i)

theorem Agrees.compatible (h : Agrees R μ ν) : Compatible R μ :=
  fun i j => (Measure.restrict_congr_mono inter_subset_left (h i)).symm.trans
    (Measure.restrict_congr_mono inter_subset_right (h j))

theorem Agrees.apply (h : Agrees R μ ν) (i : κ) {S : Set M} (hs : S ⊆ R i) :
    ν S = μ i S := by
  rw [← Measure.restrict_eq_self ν hs, h i, Measure.restrict_eq_self _ hs]

omit [MeasurableSpace M] in
private theorem cover_eq (cover : ∀ x, ∃ i, x ∈ R i) : (⋃ i, R i) = univ :=
  eq_univ_iff_forall.mpr fun x => mem_iUnion.mpr (cover x)

section
variable [Countable κ]

theorem Agrees.unique (h : Agrees R μ ν) (cover : ∀ x, ∃ i, x ∈ R i)
    (h' : Agrees R μ ν') : ν = ν' :=
  Measure.ext_of_iUnion_eq_univ (cover_eq cover) fun i => (h i).trans (h' i).symm

variable (hm : ∀ i, MeasurableSet (R i)) (cover : ∀ x, ∃ i, x ∈ R i)
  (hc : Compatible R μ)

include hm cover hc in
theorem existsUnique_glue : ∃! ν, Agrees R μ ν := by
  suffices ∃ ν, Agrees R μ ν by
    obtain ⟨ν, h⟩ := this
    exact ⟨ν, h, fun _ h' => h'.unique cover h⟩
  cases isEmpty_or_nonempty κ with
  | inl hempty => exact ⟨0, fun i => isEmptyElim i⟩
  | inr hne =>
    obtain ⟨u, hu⟩ := exists_surjective_nat κ
    let D := disjointed (fun n => R (u n))
    have hd : ∀ n, MeasurableSet (D n) := MeasurableSet.disjointed (fun n => hm (u n))
    have hu' : (⋃ n, D n) = univ := by
      rw [show (⋃ n, D n) = ⋃ n, R (u n) from iUnion_disjointed, hu.iUnion_comp R, cover_eq cover]
    refine ⟨Measure.sum fun n => (μ (u n)).restrict (D n), fun i => ?_⟩
    rw [Measure.restrict_sum _ (hm i)]
    calc
      _ = Measure.sum (fun n => ((μ i).restrict (R i)).restrict (D n)) := by
        congr 1
        funext n
        rw [Measure.restrict_restrict (hm i), Measure.restrict_restrict (hd n),
          inter_comm (R i)]
        exact Measure.restrict_congr_mono
          (inter_subset_inter_left _ (disjointed_le (fun n => R (u n)) n)) (hc (u n) i)
      _ = _ := by
        rw [← Measure.restrict_iUnion (disjoint_disjointed _) hd, hu', Measure.restrict_univ]

/-- The measure determined by the local densities. -/
def glue : Measure M := (existsUnique_glue hm cover hc).exists.choose

theorem agrees : Agrees R μ (glue hm cover hc) :=
  (existsUnique_glue hm cover hc).exists.choose_spec

end

/-- For a finite cover, finiteness on each whole domain suffices. -/
theorem Agrees.finite [Finite κ] (h : Agrees R μ ν) (cover : ∀ x, ∃ i, x ∈ R i)
    (hμ : ∀ i, μ i (R i) < ∞) : IsFiniteMeasure ν := by
  constructor
  have hu : (⋃ i ∈ (univ : Set κ), R i) = univ := by simp [cover_eq cover]
  rw [← hu]
  refine measure_biUnion_lt_top finite_univ fun i _ => ?_
  rw [h.apply i Subset.rfl]
  exact hμ i

variable [TopologicalSpace M]

/-- Local finiteness is only required at points inside the chart. -/
theorem Agrees.locallyFinite (h : Agrees R μ ν) (cover : ∀ x, ∃ i, x ∈ R i)
    (ho : ∀ i, IsOpen (R i)) (hμ : ∀ i, ∀ x ∈ R i, (μ i).FiniteAtFilter (𝓝 x)) :
    IsLocallyFiniteMeasure ν := by
  constructor
  intro x
  obtain ⟨i, hi⟩ := cover x
  obtain ⟨S, hS, hs⟩ := hμ i x hi
  refine ⟨S ∩ R i, inter_mem hS ((ho i).mem_nhds hi), ?_⟩
  rw [h.apply i inter_subset_right]
  exact (measure_mono inter_subset_left).trans_lt hs

/-- Compactness avoids any uniform bound up to the boundary of a chart. -/
theorem Agrees.finite_of_compact [CompactSpace M] (h : Agrees R μ ν)
    (cover : ∀ x, ∃ i, x ∈ R i) (ho : ∀ i, IsOpen (R i))
    (hμ : ∀ i, ∀ x ∈ R i, (μ i).FiniteAtFilter (𝓝 x)) : IsFiniteMeasure ν := by
  let := h.locallyFinite cover ho hμ
  exact ⟨isCompact_univ.measure_lt_top⟩

end Kahler.GluedMeasure
