module

public import Kahler.FiberChartLoss
public import Kahler.ChartDistance
import Kahler.ChartBiLip

/-! # A uniform inner ball in a coordinate projection

A fixed ambient clearance from the chart boundary puts the possible
centers in a compact subset of the target. Its inverse image admits a
uniform thickening and a forward Lipschitz bound. Neither the center
of a containing coordinate polydisc nor its radius enters the estimate.
-/
@[expose] public section
namespace Kahler
open Metric Set Filter
open scoped Topology

variable {X E κ : Type*} [MetricSpace X] [MetricSpace E] {U : ℝ}

/-- The set of centers whose open ball fits in a given set is closed. -/
theorem isClosed_ball_subset (V : Set X) (U : ℝ) :
    IsClosed {x | ball x U ⊆ V} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨y,hy,out⟩ := not_subset.mp (show ¬ ball x U ⊆ V from hx)
  have near : x ∈ ball y U := mem_ball'.mpr (mem_ball.mp hy)
  exact mem_of_superset (isOpen_ball.mem_nhds near) fun _ hz sub =>
    out (sub (mem_ball'.mpr (mem_ball.mp hz)))

/-- A forward chart with a local Lipschitz bound maps sufficiently
small coordinate balls into the prescribed ambient balls. -/
theorem inner_chart_ball [CompactSpace X] [ProperSpace E] (e : OpenPartialHomeomorph E X)
    (lip : LocallyLipschitzOn e.source e) (hU : 0 < U) :
    ∃ k : ℝ, 0 < k ∧ ∀ x, ball x U ⊆ e.target → ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ z ∈ closedBall (e.symm x) (k*t), z ∈ e.source ∧ e z ∈ ball x t := by
  let K := {x | ball x U ⊆ e.target}
  have sub : K ⊆ e.target := fun x hx => hx (mem_ball_self hU)
  have ck : IsCompact K := (isClosed_ball_subset _ _).isCompact
  have cp := ck.image_of_continuousOn (e.continuousOn_symm.mono sub)
  have inc : e.symm '' K ⊆ e.source := image_subset_iff.mpr fun _ hx => e.map_target (sub hx)
  obtain ⟨δ,hd,fit⟩ := cp.exists_cthickening_subset_open e.open_source inc
  obtain ⟨L,bound⟩ := (lip.mono fit).exists_lipschitzOnWith_of_compact cp.cthickening
  have hp := add_pos_of_nonneg_of_pos L.coe_nonneg zero_lt_one
  let k := min δ ((L : ℝ)+1)⁻¹
  have hk : 0 < k := lt_min hd (inv_pos.mpr hp)
  refine ⟨k,hk,fun x hx t ht ht' z hz => ?_⟩
  have near := closedBall_subset_cthickening (mem_image_of_mem e.symm (show x ∈ K from hx)) δ
  have hz' := near (closedBall_subset_closedBall
    ((mul_le_of_le_one_right hk.le ht').trans (min_le_left _ _)) hz)
  refine ⟨fit hz', mem_ball.mpr ?_⟩
  have d := bound.dist_le_mul z hz' (e.symm x) (near (mem_closedBall_self hd.le))
  rw [e.right_inv (sub hx)] at d
  calc
    _ ≤ L * (k*t) := d.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) L.coe_nonneg)
    _ < ((L:ℝ)+1) * (k*t) := mul_lt_mul_of_pos_right (lt_add_one _) (mul_pos hk ht)
    _ ≤ ((L:ℝ)+1) * (((L:ℝ)+1)⁻¹ * t) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_right _ _) ht.le) hp.le
    _ = t := mul_inv_cancel_left₀ hp.ne' t

namespace ComplexCover.Potential.BackgroundDistance
variable {m : ℕ} [CompactSpace X] [Fintype κ] {a : ComplexCover (Fin (m+1)) κ X}
  {b : a.Potential}

/-- The constants are uniform across all charts and all centers with
the given ambient clearance. One may take the upper scale to be one. -/
theorem inner_projection_ball (hd : b.BackgroundDistance) (hU : 0 < U) :
    ∃ k t₀ : ℝ, 0 < k ∧ 0 < t₀ ∧ ∀ i x, ball x U ⊆ (a.e i).target →
      ∀ t : ℝ, 0 < t → t ≤ t₀ →
        closedBall (a.planeProjection i x) (k*t) ⊆ a.planeProjection i '' ball x t := by
  have lip (i : κ) : LocallyLipschitzOn (a.e i).source (a.e i) := by
    intro z hz
    obtain ⟨L,V,hv,bound⟩ := hd.chart_forward i z hz
    exact ⟨L,V,mem_nhdsWithin_of_mem_nhds hv,bound⟩
  choose c pos fit using fun i => inner_chart_ball (a.e i) (lip i) hU
  obtain ⟨k,hk,small⟩ := (finite_range c).isCompact.exists_forall_le' continuousOn_id
    (by rintro _ ⟨i,rfl⟩; exact pos i)
  refine ⟨k,1,hk,zero_lt_one,fun i x hx t ht ts y hy => ?_⟩
  let z := (a.e i).symm x
  let w := (planeSplit m).symm (y, (planeSplit m z).2)
  have near : w ∈ closedBall z (c i * t) := by
    rw [mem_closedBall, ← (isometry_planeSplit m).dist_eq]
    unfold w
    rw [ContinuousLinearEquiv.apply_symm_apply, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact (mem_closedBall.mp hy).trans (mul_le_mul_of_nonneg_right (small _ (mem_range_self i)) ht.le)
  obtain ⟨src,mem⟩ := fit i x hx t ht ts w near
  refine ⟨a.e i w,mem,?_⟩
  change (planeSplit m ((a.e i).symm (a.e i w))).1 = y
  rw [(a.e i).left_inv src]
  exact congrArg Prod.fst ((planeSplit m).apply_symm_apply (y,(planeSplit m z).2))

end ComplexCover.Potential.BackgroundDistance
end Kahler
