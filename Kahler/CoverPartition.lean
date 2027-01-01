module

public import Kahler.CoverSmoothing

/-! # Cutoffs subordinate to a compact complex cover

Group the small-radius partition by chart. A closed ball of half the
Lebesgue radius contains the support of each summand, including its
boundary. Only the given transition maps are needed for regularity.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Set Metric

variable {ι κ M : Type*} [Fintype ι] [Fintype κ] [MetricSpace M] [CompactSpace M]
  (a : ComplexCover ι κ M)

theorem exists_partition :
    ∃ p : a.Partition, (∀ i x, 0 ≤ p.w i x) ∧ ∀ i, p.w i ∈ a.Test := by
  classical
  obtain ⟨r, hr, hc⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun i => (a.e i).open_target) (fun x _ => mem_iUnion.mpr (a.covers x))
  obtain ⟨s, ψ, hn, h₁, hs⟩ := a.test_partition (half_pos hr)
  choose chart hchart using fun j : s => hc j.val (mem_univ _)
  let w (i : κ) := ∑ j : {j : s // chart j = i}, ψ j.val
  have one (x : M) : ∑ i, a.val (w i) x = 1 := by
    simp only [w, a.val_sum]
    exact (Fintype.sum_fiberwise chart (fun j => a.val (ψ j) x)).trans (h₁ x)
  have supp (i : κ) : tsupport (a.val (w i)) ⊆ (a.e i).target := by
    let K (j : {j : s // chart j = i}) := closedBall j.val.val (r / 2)
    refine Subset.trans (b := ⋃ j, K j)
      (closure_minimal ?_ (isClosed_iUnion_of_finite fun _ => isClosed_closedBall)) ?_
    · intro x hx
      simp only [Function.mem_support, w, a.val_sum] at hx
      obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
      exact mem_iUnion.mpr ⟨j, mem_closedBall.mpr (hs j.val x hj)⟩
    · refine iUnion_subset fun j => ?_
      have h := hchart j.val
      rw [j.property] at h
      exact (closedBall_subset_ball (half_lt_self hr)).trans h
  refine ⟨⟨fun i => a.val (w i), fun i => a.continuous_val _, one, supp,
    fun i j => (a.smooth (w i) j).of_le (by norm_num)⟩, ?_, fun i => (w i).property⟩
  intro i x
  change 0 ≤ a.val (w i) x
  unfold w
  rw [a.val_sum]
  exact Finset.sum_nonneg fun j _ => hn j.val x

/-- A fixed partition independent of the choice of potentials. -/
def cutoffs : a.Partition := a.exists_partition.choose

theorem cutoffs_nonneg (i : κ) (x : M) : 0 ≤ a.cutoffs.w i x :=
  a.exists_partition.choose_spec.1 i x

theorem cutoffs_test (i : κ) : a.cutoffs.w i ∈ a.Test :=
  a.exists_partition.choose_spec.2 i

end Kahler.ComplexCover
