module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Separation.Regular

/-! # Density by local approximation on compact patches

Each step may shrink the open set on which the previous approximation
is good. Keeping the closure of each processed patch in that open set
allows the steps to be composed without any openness assumption on R.
-/
@[expose] public section
namespace Kahler
open Set

theorem dense_of_patches {X E : Type*} [TopologicalSpace X] [RegularSpace X]
    [CompactSpace X] [PseudoMetricSpace E] (R : E → X → Prop)
    (patch : ∀ x, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∀ K : Set X, IsCompact K → ∀ U : Set X, IsOpen U → K ⊆ U →
        ∀ u : E, (∀ y ∈ U, R u y) → ∀ ε : ℝ, 0 < ε →
          ∃ v : E, dist v u < ε ∧ ∃ O : Set X, IsOpen O ∧ K ⊆ O ∧
            ∀ y ∈ O ∪ V, R v y) :
    Dense {u : E | ∀ x, R u x} := by
  let P (s : Set X) := ∀ K : Set X, IsCompact K → ∀ U : Set X, IsOpen U → K ⊆ U →
    ∀ u : E, (∀ y ∈ U, R u y) → ∀ ε : ℝ, 0 < ε →
      ∃ v : E, dist v u < ε ∧ ∃ O : Set X, IsOpen O ∧ K ∪ closure s ⊆ O ∧
        ∀ y ∈ O, R v y
  have all : P univ := by
    refine isCompact_univ.induction_on (p := P) ?_ ?_ ?_ ?_
    · intro K _ U op sub u good ε he
      exact ⟨u, by rwa [dist_self], U, op, by simpa only [closure_empty, union_empty], good⟩
    · intro s t sub ht K hK U op inc u good ε he
      obtain ⟨v, d, O, ho, inside, reg⟩ := ht K hK U op inc u good ε he
      exact ⟨v, d, O, ho, (union_subset_union_right K (closure_mono sub)).trans inside, reg⟩
    · intro s t hs ht K hK U op inc u good ε he
      obtain ⟨v, dv, O, ho, io, hv⟩ := hs K hK U op inc u good _ (half_pos he)
      obtain ⟨w, dw, W, hw, iw, reg⟩ :=
        ht _ (hK.union isClosed_closure.isCompact) O ho io v hv _ (half_pos he)
      refine ⟨w, (dist_triangle w v u).trans_lt ?_, W, hw, ?_, reg⟩
      · exact (add_lt_add dw dv).trans_eq (add_halves ε)
      · rwa [closure_union, ← union_assoc]
    · intro x _
      obtain ⟨V, op, hx, step⟩ := patch x
      obtain ⟨s, near, closed, sub⟩ := exists_mem_nhds_isClosed_subset (op.mem_nhds hx)
      refine ⟨s, mem_nhdsWithin_of_mem_nhds near, ?_⟩
      intro K hK U hu inc u good ε he
      obtain ⟨v, d, O, ho, io, reg⟩ := step K hK U hu inc u good ε he
      exact ⟨v, d, O ∪ V, ho.union op, union_subset_union io (by rwa [closed.closure_eq]), reg⟩
  refine Metric.dense_iff.mpr fun u ε he => ?_
  obtain ⟨v, d, O, _, inc, good⟩ := all ∅ isCompact_empty ∅ isOpen_empty (empty_subset _)
    u (by simp) ε he
  exact ⟨v, d, fun x => good x (inc (Or.inr (subset_closure (mem_univ x))))⟩

end Kahler
