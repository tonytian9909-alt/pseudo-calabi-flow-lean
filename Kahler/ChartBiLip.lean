module

public import Kahler.ChartMetric
public import Kahler.ChartTranslationLip
import Kahler.CoverCutoff
import Kahler.CoverSmoothing
import Kahler.SlopeDifferential
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Choose

/-! # Local Lipschitz bounds in both chart directions

Straight chart segments bound the forward map. For the inverse map,
cut off linear coordinate functions and control their gradients on their
compact supports. This controls the ambient distance even when short
paths might leave the chart.
-/
@[expose] public section
namespace Kahler
open Set Metric Filter
open scoped NNReal Topology

variable {X : Type*} [MetricSpace X]

/-- For finite-dimensional targets it suffices to bound every linear
coordinate on the same set. The constants may depend on the coordinate. -/
theorem lipschitzOnWith_of_dual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : X → E} {s : Set X}
    (h : ∀ L : E →L[ℝ] ℝ, ∃ K, LipschitzOnWith K (L ∘ f) s) :
    ∃ K, LipschitzOnWith K f s := by
  let e := (Module.finBasis ℝ E).equivFunL
  let L (j : Fin (Module.finrank ℝ E)) := (ContinuousLinearMap.proj j).comp e.toContinuousLinearMap
  choose K hk using fun j => h (L j)
  have lip : LipschitzOnWith (Finset.univ.sup K) (e ∘ f) s := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy =>
      (dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)).mpr fun j => ?_
    exact ((hk j).weaken (Finset.le_sup (Finset.mem_univ j))).dist_le_mul x hx y hy
  refine ⟨‖e.symm.toContinuousLinearMap‖₊ * Finset.univ.sup K, ?_⟩
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
    e.symm.lipschitzWith.comp_lipschitzOnWith lip

namespace ComplexCover
variable {ι κ : Type*} [Fintype ι] {a : ComplexCover ι κ X}

namespace Potential.BackgroundDistance
variable [DecidableEq ι] {b : a.Potential} (base : b.BackgroundDistance)
include base

theorem lipschitz_of_compactSupport {f : X → ℝ} (hf : a.Twice f) (hc : HasCompactSupport f) :
    ∃ K, LipschitzWith K f := by
  have ct := b.continuous_length (f := f) fun i => (hf i).of_le (by norm_num)
  obtain ⟨C, cap⟩ := (show IsCompact (tsupport f) from hc).bddAbove_image
    (ct.const_mul (Real.sqrt 2)).continuousOn
  have le (x : X) : Real.sqrt 2 * b.length f x ≤ C.toNNReal := by
    by_cases hx : x ∈ tsupport f
    · exact (cap (mem_image_of_mem _ hx)).trans (Real.le_coe_toNNReal C)
    rw [b.length_zero_of_notMem_tsupport hx, mul_zero]
    exact C.toNNReal.coe_nonneg
  refine ⟨C.toNNReal, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Real.dist_eq, ← Chain.distance_eq (base x y)]
  exact b.test_distance_bound (Chain.Linked.of_isGLB base) hf C.toNNReal.coe_nonneg le x y

theorem chart_inverse (i : κ) (x : X) (hx : x ∈ (a.e i).target) :
    ∃ K : ℝ≥0, ∃ s ∈ 𝓝 x, LipschitzOnWith K (a.e i).symm s := by
  let e := a.e i
  obtain ⟨r, hr, sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (e.open_source.mem_nhds (e.map_target hx))
  let χ : ContDiffBump (e.symm x) := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  have supp : tsupport χ ⊆ e.source := by rw [χ.tsupport_eq]; exact sub
  let s := e.target ∩ {y | χ (e.symm y) = 1}
  have near : s ∈ 𝓝 x := inter_mem (e.open_target.mem_nhds hx)
    ((e.continuousAt_symm hx).eventually χ.eventuallyEq_one)
  suffices ∃ K, LipschitzOnWith K e.symm s by
    obtain ⟨K,h⟩ := this
    exact ⟨K,s,near,h⟩
  apply lipschitzOnWith_of_dual
  intro L
  let g := fun y => χ y * L y
  have compact : HasCompactSupport g := χ.hasCompactSupport.mul_right
  have subg : tsupport g ⊆ e.source := tsupport_mul_subset_left.trans supp
  let f := e.target.indicator (g ∘ e.symm)
  have reg : a.Twice f := a.contDiffOn_indicator (by norm_num)
    (χ.contDiff.mul L.contDiff) compact subg
  obtain ⟨K,hK⟩ := base.lipschitz_of_compactSupport reg
    (Cutoff.in_coordinates e.symm compact subg).1
  have eq : EqOn (L ∘ e.symm) f s := by
    intro y hy
    have one : χ (e.symm y) = 1 := hy.2
    simp only [f, g, indicator_of_mem hy.1, Function.comp_apply, one, one_mul]
  exact ⟨K, fun y hy z hz => by rw [eq hy, eq hz]; exact hK y z⟩

theorem chart_forward (i : κ) (z : ι → ℂ) (hz : z ∈ (a.e i).source) :
    ∃ K : ℝ≥0, ∃ s ∈ 𝓝 z, LipschitzOnWith K (a.e i) s := by
  obtain ⟨r, hr, sub⟩ := nhds_basis_closedBall.mem_iff.mp ((a.e i).open_source.mem_nhds hz)
  obtain ⟨K, hK⟩ := b.chartDistance_le_on (convex_closedBall z r) (isCompact_closedBall z r) sub
  refine ⟨K, closedBall z r, closedBall_mem_nhds _ hr, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  rw [← Chain.distance_eq (base _ _)]
  exact hK x hx y hy

theorem chartBiLip (i : κ) : ChartBiLip (a.e i) :=
  ⟨base.chart_forward i, base.chart_inverse i⟩

end Potential.BackgroundDistance

/-- The inverse chart bound alone is enough to transfer local C¹ regularity
of a function to a local Lipschitz estimate for the ambient metric. -/
theorem locallyLipschitz_of_chartInverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (lip : ∀ i, ∀ x ∈ (a.e i).target, ∃ K, ∃ s ∈ 𝓝 x, LipschitzOnWith K (a.e i).symm s)
    {f : X → E} (hf : ∀ i, ContDiffOn ℝ 1 (f ∘ a.e i) (a.e i).source) :
    LocallyLipschitz f := by
  intro x
  obtain ⟨i, hi⟩ := a.covers x
  let e := a.e i
  obtain ⟨L, s, hs, ls⟩ := lip i x hi
  obtain ⟨K, t, ht, kt⟩ := ((hf i).contDiffAt
    (e.open_source.mem_nhds (e.map_target hi))).exists_lipschitzOnWith
  let q := s ∩ (e.target ∩ e.symm ⁻¹' t)
  have hq : q ∈ 𝓝 x := inter_mem hs (inter_mem (e.open_target.mem_nhds hi)
    ((e.continuousAt_symm hi).preimage_mem_nhds ht))
  have bound := kt.comp (ls.mono (show q ⊆ s from inter_subset_left)) (fun _ h => h.2.2)
  refine ⟨K * L, q, hq, fun y hy z hz => ?_⟩
  simpa only [Function.comp_apply, (a.e i).right_inv hy.2.1, (a.e i).right_inv hz.2.1] using
    bound hy hz

theorem lipschitz_of_chartBiLip [CompactSpace X] (h : ∀ i, ChartBiLip (a.e i))
    (f : X → ℝ) (hf : a.Twice f) : ∃ K, LipschitzWith K f := by
  have lip := locallyLipschitz_of_chartInverse (a := a) (f := f) (fun i => (h i).2)
    (fun i => (hf i).of_le (by norm_num))
  obtain ⟨K, bound⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_univ
    lip.locallyLipschitzOn
  exact ⟨K, lipschitzOnWith_univ.mp bound⟩

end ComplexCover
end Kahler
