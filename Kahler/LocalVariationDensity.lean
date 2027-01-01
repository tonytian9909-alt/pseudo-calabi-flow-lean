module

public import Kahler.VariationDensity

/-! # Determining order-zero functionals by local potential variations

The usual partition of unity on a finite cover only promises two
derivatives. Here admissibility uses four, so we normalize a finite
subcover of fourth-order chart bumps. The original cover can be infinite.
-/
@[expose] public section
namespace Kahler.ComplexCover
open Filter Set Metric
open scoped Topology

variable {ι κ M : Type*} [Fintype ι] [MetricSpace M] [CompactSpace M]
  {a : ComplexCover ι κ M}

/-- Localize a fourth-order test to prescribed neighborhoods. Each
summand is nonnegative wherever the original function is nonnegative. -/
theorem localize_test4_subordinate {U : M → Set M} (hU : ∀ x, U x ∈ 𝓝 x)
    {g : C(M,ℝ)} (hg : (g : M → ℝ) ∈ a.Test4) :
    ∃ s : Finset M, ∃ f : s → C(M,ℝ), (∑ j, f j) = g ∧
      ∀ j, (f j : M → ℝ) ∈ a.Test4 ∧ tsupport (f j) ⊆ U j.val ∧
        ∀ y, 0 ≤ g y → 0 ≤ f j y := by
  have bump (x : M) : ∃ b : a.Test4, 0 < b.val x ∧ (∀ y, 0 ≤ b.val y) ∧
      tsupport b.val ⊆ U x := by
    obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp (hU x)
    obtain ⟨f,hf,pos,nonneg,supp⟩ := a.exists_chart_bump le_rfl hr x
    refine ⟨⟨f,hf⟩,pos,nonneg,Subset.trans (b := closedBall x r)
      (closure_minimal ?_ isClosed_closedBall) sub⟩
    exact fun y hy => mem_closedBall.mpr (supp y hy)
  choose b hp hn hs using bump
  obtain ⟨s,cover⟩ := isCompact_univ.elim_finite_subcover
    (fun x => {y | 0 < (b x).val y})
    (fun x => isOpen_lt continuous_const (a.continuous_test4 (b x)))
    (fun x _ => mem_iUnion.mpr ⟨x,hp x⟩)
  let D := ∑ j : s, b j.val
  have total (y : M) : D.val y = ∑ j : s, (b j.val).val y := by
    change a.Test4.subtype (∑ j : s, b j.val) y = _
    rw [map_sum, Finset.sum_apply]
    rfl
  have pos (y : M) : 0 < D.val y := by
    obtain ⟨x,hx,hy⟩ := mem_iUnion₂.mp (cover (mem_univ y))
    rw [total]
    exact Finset.sum_pos' (fun j _ => hn j.val y) ⟨⟨x,hx⟩, Finset.mem_univ _, hy⟩
  let f (j : s) : a.Test4 := ⟨(b j.val).val * ((g : M → ℝ) / D.val),
    fun i => ((b j.val).property i).mul ((hg i).div (D.property i) (fun _ _ => (pos _).ne'))⟩
  refine ⟨s,fun j => ⟨(f j).val,a.continuous_test4 (f j)⟩,?_,
    fun j => ⟨(f j).property,tsupport_mul_subset_left.trans (hs j.val),
      fun y hy => mul_nonneg (hn j.val y) (div_nonneg hy (pos y).le)⟩⟩
  ext y
  rw [sum_apply]
  change (∑ j : s, (b j.val).val y * (g y / D.val y)) = g y
  rw [← Finset.sum_mul, ← total, mul_div_cancel₀ _ (pos y).ne']

/-- Localize a fourth-order test without losing a derivative. The chart
of each summand is fixed by the center of its bump. -/
theorem localize_test4 {g : C(M,ℝ)} (hg : (g : M → ℝ) ∈ a.Test4) :
    ∃ s : Finset M, ∃ f : s → C(M,ℝ), (∑ j, f j) = g ∧
      ∀ j, (f j : M → ℝ) ∈ a.Test4 ∧ tsupport (f j) ⊆ (a.e (a.index j.val)).target := by
  obtain ⟨s,f,sum,loc⟩ := localize_test4_subordinate
    (U := fun x => (a.e (a.index x)).target)
    (fun x => (a.e (a.index x)).open_target.mem_nhds (a.mem x)) (g := g) hg
  exact ⟨s,f,sum,fun j => ⟨(loc j).1,(loc j).2.1⟩⟩

namespace Potential
variable [DecidableEq ι]

/-- Testing on admissible variations supported inside a single chart
determines every continuous linear functional on continuous functions. -/
theorem eq_of_local_variations (b : a.Potential) {T S : C(M,ℝ) →L[ℝ] ℝ}
    (eq : ∀ (i : κ) (v : a.Potential) (g : C(M,ℝ)), b.Represents v g →
      tsupport g ⊆ (a.e i).target → T g = S g) : T = S := by
  apply b.eq_of_variations
  intro v g rep
  obtain ⟨s,f,sum,localize⟩ := localize_test4 (a := a) (g := g) rep.smooth
  rw [← sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨reg,supp⟩ := localize j
  have small := (b.eventually_admissible ⟨f j,reg⟩).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨t,ht,z,hz⟩ := (eventually_mem_nhdsWithin.and small).exists
  have h := eq _ z (t • f j) hz ((tsupport_smul_subset_right (fun _ => t) (f j)).trans supp)
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
  exact mul_left_cancel₀ (ne_of_gt ht) h

end Potential
end Kahler.ComplexCover
