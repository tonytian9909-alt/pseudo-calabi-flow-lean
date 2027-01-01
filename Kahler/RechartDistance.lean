module

public import Kahler.BallRefinement
public import Kahler.ChartLinked
import Kahler.BackgroundConnected
import Kahler.CurveStep
import Kahler.Dbar.DbarVectorChange
import Kahler.UpperSpeed

/-! # Chart distance under a change of complex coordinates

A straight segment in one atlas need not be straight in the other, or
even lie in a single chart. Compare the distances along the segment
using the upper right speed at each point. For the reverse comparison
the retained chart may differ from the original chart.
-/
@[expose] public section
namespace Kahler.ComplexCover
open Filter Set Matrix ComplexCoordinates
open scoped Topology

variable {ι κ X J : Type*} [Fintype ι] [DecidableEq ι]
local notation "W" => (ι → ℂ)

theorem Rechart.speed [TopologicalSpace X] {a : ComplexCover ι κ X}
    (r : a.Rechart J) (b : a.Potential) {j : J} {y : W}
    (hy : y ∈ (r.atlas.e j).source) (v : W) :
    (r.pull b).speed j y v =
      b.speed (r.old j) (r.change j y) (fderiv ℝ (r.change j) y v) := by
  have d := (r.hol j).differentiable (by simp) y
  have e : fderiv ℝ (r.change j) y v = v ᵥ* jac (r.change j) y := by
    rw [d.fderiv_restrictScalars ℝ]
    exact fderiv_vecMul d v
  unfold Potential.speed
  rw [e, r.metric b hy, star_vecMul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec v]

variable [MetricSpace X] {a : ComplexCover ι κ X} {c : ComplexCover ι J X}

/-- A local speed inequality between two chart systems suffices to
control the infimum of all chain lengths on the common base. -/
theorem Potential.chartDistance_le_of_local_speed [PreconnectedSpace X]
    (b : a.Potential) (k : c.Potential)
    (localBound : ∀ i z, z ∈ (a.e i).source →
      ∃ (j : J) (F : W → W), F z ∈ (c.e j).source ∧ c.e j ∘ F =ᶠ[𝓝 z] a.e i ∧
        DifferentiableAt ℝ F z ∧ ∀ v, k.speed j (F z) (fderiv ℝ F z v) ≤ b.speed i z v)
    (x y : X) : k.chartDistance x y ≤ b.chartDistance x y := by
  refine (b.linked.isGLB x y).2 ?_
  intro r p
  change Chain b.step x y r at p
  induction p with
  | refl x => exact (Chain.diag _ _).le
  | reverse _ ih => exact (Chain.symm _ _ _).trans_le ih
  | append _ _ ih jh => exact (Chain.triangle k.linked _ _ _).trans (add_le_add ih jh)
  | @edge x y r hr edge =>
    obtain ⟨i,z,v,rfl,rfl,seg⟩ := edge
    let p (t : ℝ) := z + t • v
    let γ := a.e i ∘ p
    let f (t : ℝ) := k.chartDistance (γ 0) (γ t)
    have line : Continuous p := continuous_const.add (continuous_id.smul continuous_const)
    have path : ContinuousOn γ (Icc 0 1) :=
      (a.e i).continuousOn.comp line.continuousOn (fun t ht => (seg t ht).1)
    have cf : ContinuousOn f (Icc 0 1) :=
      (k.continuous_chartDistance k.linked _).comp_continuousOn path
    have bound := sub_le_integral_of_right_slope zero_le_one cf
        (continuousOn_const (c := r)) (by
      intro s hs L hl
      obtain ⟨src,cost⟩ := seg s (mem_Icc_of_Ico hs)
      obtain ⟨j,F,hj,eq,d,le⟩ := localBound i (p s) src
      have dp : HasDerivAt p v s := by
        simpa only [one_smul] using ((hasDerivAt_id' s).smul_const v).const_add z
      rw [← b.speed_sq src] at cost
      have h := (le v).trans ((sq_le_sq₀ (b.speed_nonneg _ _ _) hr).mp cost)
      have est := k.chartDistance_curve hj
        (d.hasFDerivAt.comp_hasDerivAt s dp).hasDerivWithinAt (h.trans_lt hl)
      have near : ∀ᶠ t in 𝓝[>] s, c.e j (F (p t)) = γ t :=
        dp.continuousAt.continuousWithinAt.tendsto.eventually eq
      filter_upwards [est,near] with t ht he
      change k.chartDistance (c.e j (F (p s))) (c.e j (F (p t))) ≤ _ at ht
      rw [he, show c.e j (F (p s)) = γ s from eq.eq_of_nhds] at ht
      exact (sub_le_iff_le_add'.mpr (Chain.triangle k.linked (γ 0) (γ s) (γ t))).trans ht)
    rw [show f 0 = 0 from Chain.diag _ _, sub_zero] at bound
    simpa [f, γ, p] using bound

/-- The chart systems need not have the same index set. -/
theorem Rechart.chartDistance [PreconnectedSpace X] (r : a.Rechart J) (b : a.Potential) :
    (r.pull b).chartDistance = b.chartDistance := by
  funext x y
  apply le_antisymm
  · refine b.chartDistance_le_of_local_speed (r.pull b) ?_ x y
    intro i z hi
    obtain ⟨j,hj⟩ := r.covers (a.e i z)
    let F := (r.change j).symm ∘ a.tr i (r.old j)
    have comp : r.change j ∘ F = a.tr i (r.old j) :=
      funext fun _ => (r.change j).apply_symm_apply _
    have rel (w) : r.change j (F w) = a.tr i (r.old j) w := congrFun comp w
    have src : F z ∈ (r.atlas.e j).source := by
      change r.change j (F z) ∈ (a.e (r.old j)).source
      rw [rel]
      exact a.tr_mem hj
    have d : DifferentiableAt ℝ F z :=
      ((r.inv j).restrict_scalars ℝ |>.differentiable (by simp) _).comp z
        (((a.transition i (r.old j) z hi hj).restrict_scalars ℝ).differentiableAt (by norm_num))
    refine ⟨j,F,src,?_,d,fun v => ?_⟩
    · filter_upwards [a.tr_local hi hj] with w hw
      change r.atlas.e j (F w) = _
      rw [r.apply, rel]
      exact hw
    · have dc := (r.hol j).restrict_scalars ℝ |>.differentiable (by simp) (F z)
      rw [r.speed b src, ← ContinuousLinearMap.comp_apply, ← fderiv_comp z dc d, comp, rel]
      exact (b.speed_transition hi hj v).ge
  · refine (r.pull b).chartDistance_le_of_local_speed b ?_ x y
    intro j y hy
    exact ⟨r.old j, r.change j, r.mem hy, EventuallyEq.rfl,
      (r.hol j).restrict_scalars ℝ |>.differentiable (by simp) y, fun v => (r.speed b hy v).ge⟩

namespace Potential.BackgroundDistance
variable {b : a.Potential}

theorem rechart (hd : b.BackgroundDistance) (r : a.Rechart J) :
    (r.pull b).BackgroundDistance := by
  intro x y
  let : Nonempty X := ⟨x⟩
  let := hd.connected
  rw [← show b.chartDistance x y = dist x y from Chain.distance_eq (hd x y),
    ← r.chartDistance b]
  exact (r.pull b).linked.isGLB x y

theorem onBalls [CompactSpace X] (hd : b.BackgroundDistance) :
    b.onBalls.BackgroundDistance := hd.rechart a.ballRechart

end Potential.BackgroundDistance
end Kahler.ComplexCover
