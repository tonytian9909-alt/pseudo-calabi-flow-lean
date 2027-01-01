module

public import Kahler.ChartSpeed
public import Kahler.ChartDistance
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Linarith

/-! # Reachability and continuity for chart-chain distances

Each positive cost permits a whole neighborhood of the starting point.
Linkedness therefore holds on a preconnected space. It also transfers
between any two potentials on the same cover, without compactness of
the underlying space or a uniform metric comparison.
-/
@[expose] public section
namespace Kahler
open Set Filter Metric
open scoped Topology

namespace Chain
variable {X : Type*} {w v : X → X → ℝ → Prop}

/-- For reachability the cost can be chosen for each edge separately. -/
theorem Linked.of_edges (hw : Linked w)
    (edge : ∀ x y r, 0 ≤ r → w x y r → ∃ s, 0 ≤ s ∧ v x y s) : Linked v := by
  intro x y
  obtain ⟨r,h⟩ := hw x y
  induction h with
  | refl x => exact ⟨0,.refl x⟩
  | edge hr he =>
    obtain ⟨s,hs,e⟩ := edge _ _ _ hr he
    exact ⟨s,.edge hs e⟩
  | reverse _ ih =>
    obtain ⟨_,p⟩ := ih
    exact ⟨_,.reverse p⟩
  | append _ _ ih jh =>
    obtain ⟨_,p⟩ := ih
    obtain ⟨_,q⟩ := jh
    exact ⟨_,.append p q⟩

theorem abs_sub_le (link : Linked w) (x y z : X) :
    |distance w x y - distance w x z| ≤ distance w y z := by
  have l := triangle link x z y
  rw [symm w z y] at l
  exact abs_le.mpr ⟨by linarith only [triangle link x y z],by linarith only [l]⟩

end Chain

namespace ComplexCover.Potential
variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι]

section
variable [TopologicalSpace X] {a : ComplexCover ι κ X} (k : a.Potential)

/-- The whole segment is compact, so changing the metric preserves
admissibility at some finite cost. -/
theorem step_of_step {b : a.Potential} {x y : X} {r : ℝ} (edge : b.step x y r) :
    ∃ s, 0 ≤ s ∧ k.step x y s := by
  obtain ⟨i,z,v,hx,hy,seg⟩ := edge
  have c : ContinuousOn (fun t : ℝ => k.speed i (z + t • v) v) (Icc 0 1) := by
    have d : Continuous (fun t : ℝ => (z + t • v,v)) :=
      (continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const
    exact fun t ht => ((k.continuousAt_speed (seg t ht).1 v).comp_of_eq
      (d.continuousAt (x := t)) rfl).continuousWithinAt
  obtain ⟨s,upper⟩ := isCompact_Icc.bddAbove_image c
  have le (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : k.speed i (z + t • v) v ≤ s :=
    upper (mem_image_of_mem _ ht)
  refine ⟨s,(k.speed_nonneg _ _ _).trans (le 0 ⟨le_rfl,zero_le_one⟩),
    i,z,v,hx,hy,fun t ht => ⟨(seg t ht).1,?_⟩⟩
  rw [← k.speed_sq (seg t ht).1]
  exact pow_le_pow_left₀ (k.speed_nonneg _ _ _) (le t ht) 2

theorem linked_of_linked {b : a.Potential} (link : Chain.Linked b.step) :
    Chain.Linked k.step :=
  link.of_edges fun _ _ _ _ e => k.step_of_step e

/-- One chart edge of arbitrarily small positive cost reaches a neighborhood. -/
theorem small_step (x : X) {ε : ℝ} (he : 0 < ε) : ∀ᶠ y in 𝓝 x, k.step x y ε := by
  obtain ⟨i,hi⟩ := a.covers x
  let e := a.e i
  let z := e.symm x
  have hz : z ∈ e.source := e.map_target hi
  obtain ⟨p,hp,near⟩ := k.speed_near i isCompact_singleton (singleton_subset_iff.mpr hz)
  have c : ContinuousAt (fun y => (z,e.symm y - z)) x :=
    continuousAt_const.prodMk ((e.continuousAt_symm hi).sub continuousAt_const)
  have d : ContinuousAt (fun y => 2 * k.speed i z (e.symm y - z)) x :=
    continuousAt_const.mul ((k.continuousAt_speed hz _).comp_of_eq c rfl)
  have small : ∀ᶠ y in 𝓝 x, 2 * k.speed i z (e.symm y - z) < ε :=
    d (gt_mem_nhds (by simpa [z,speed] using he))
  have close : ∀ᶠ y in 𝓝 x, e.symm y ∈ ball z p :=
    (e.continuousAt_symm hi) (ball_mem_nhds _ hp)
  filter_upwards [e.open_target.mem_nhds hi,close,small] with y hy h₁ h₂
  refine ⟨i,z,e.symm y - z,e.right_inv hi,?_,fun t ht => ?_⟩
  · rw [add_sub_cancel]
    exact e.right_inv hy
  have mem : z + t • (e.symm y - z) ∈ ball z p := by
    rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt
      (by simpa only [dist_eq_norm] using mem_ball.mp h₁)
  obtain ⟨src,cmp⟩ := near z (mem_singleton _) _ mem
  refine ⟨src,?_⟩
  rw [← k.speed_sq src]
  exact pow_le_pow_left₀ (k.speed_nonneg _ _ _) ((cmp _).trans h₂.le) 2

theorem linked [PreconnectedSpace X] : Chain.Linked k.step := by
  intro x y
  let S := {z | ∃ r, Chain k.step x z r}
  have ho : IsOpen S := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro z ⟨r,h⟩
    filter_upwards [k.small_step z zero_lt_one] with t ht
    exact ⟨_,h.append (.edge zero_le_one ht)⟩
  have hc : IsOpen Sᶜ := by
    refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
    filter_upwards [k.small_step z zero_lt_one] with t ht
    rintro ⟨r,h⟩
    exact hz ⟨_,h.append (.reverse (.edge zero_le_one ht))⟩
  have eq : S = univ := IsClopen.eq_univ ⟨isOpen_compl_iff.mp hc,ho⟩ ⟨x,0,.refl x⟩
  exact show y ∈ S from eq.symm ▸ mem_univ y

end

variable [MetricSpace X] {a : ComplexCover ι κ X} (k : a.Potential)

/-- Continuity in the original topology needs no quantitative comparison
with the given distance. -/
theorem continuous_chartDistance (link : Chain.Linked k.step) (x : X) :
    Continuous (k.chartDistance x) := by
  refine continuous_iff_continuousAt.mpr fun y => Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [k.small_step y (half_pos he)] with z hz
  rw [Real.dist_eq, abs_sub_comm]
  exact ((Chain.abs_sub_le link x y z).trans
    (Chain.edge (half_pos he).le hz).distance_le).trans_lt (half_lt_self he)

end ComplexCover.Potential
end Kahler
