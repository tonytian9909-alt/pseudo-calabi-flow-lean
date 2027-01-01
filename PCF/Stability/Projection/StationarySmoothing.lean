module

public import PCF.Stability.Projection.ObservedEndpoint
import Kahler.JointInteriorLipschitz

/-! # Spatial Lipschitz estimates near a strong initial value

The local solution operator regularizes differences at a fixed positive
time. For equilibria this gives a purely spatial estimate on the initial
values. The lifespan is fixed before the order and the observation time.
-/
@[expose] public section
namespace PCF.ParabolicTheory.Operator
open Set Metric Filter Kahler.Spatial
open scoped Topology ContDiff

variable {E F W κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [Finite κ]
  {G : Operator E F} {x : E}

/-- The radius and constant are uniform for all pairs of nearby initial
values and all observations in the finite atlas. The two solutions only
need to exist up to the evaluation time. -/
theorem Theory.chart_lipschitz (th : G.Theory) (hx : x ∈ G.U)
    (e : κ → W → F →L[ℝ] ℝ) (tr : ∀ i, ∀ y ∈ closedBall (0 : W) 1, G.Translates (e i) y) :
    ∃ T : ℝ, 0 < T ∧ ∀ t ∈ Ioo 0 T, ∀ k : ℕ, ∃ r B : ℝ, 0 < r ∧ 0 < B ∧
      ∀ u v : ℝ → E, u 0 ∈ ball x r → v 0 ∈ ball x r →
        G.Solution u (Icc 0 t) → G.Solution v (Icc 0 t) →
        ballNorm ((fun i y => e i y (G.ι (u t))) - (fun i y => e i y (G.ι (v t)))) k ≤
          B * ‖u 0 - v 0‖ := by
  let := FiniteDimensional.completeSpace ℝ W
  obtain ⟨T,hT,paths⟩ := th.compact_paths (isCompact_singleton (x := x)) (singleton_subset_iff.mpr hx)
  obtain ⟨p,sol,ct⟩ := paths x (mem_singleton x)
  refine ⟨T,hT,fun t ht k => ?_⟩
  let f (i : κ) (z : E) (y : W) := e i y (G.ι (p z t))
  have joint (i : κ) (y) (hy : y ∈ closedBall (0 : W) 1) :
      ContDiffAt ℝ (k+1 : ℕ) (Function.uncurry (f i)) (x,y) :=
    (((tr i y hy).joint th sol ct ht).of_le (by simp)).comp (x,y)
      (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))
  choose C _ bd using fun i =>
    Kahler.spatial_interior_lipschitz (f i) (isCompact_closedBall _ _) k (joint i)
  obtain ⟨D,cost⟩ := (finite_range C).bddAbove
  have pos := zero_lt_one.trans_le (le_max_left (1:ℝ) D)
  obtain ⟨r,hr,near⟩ := Metric.mem_nhds_iff.mp ((eventually_all.mpr bd).and
    ((continuousAt_fst.eventually sol).and (continuousAt_snd.eventually sol)))
  rw [← ball_prod_same] at near
  refine ⟨r,max 1 D,hr,pos,fun u v hu hv su sv => ?_⟩
  obtain ⟨bound,⟨pu,iu⟩,pv,iv⟩ := near (show (u 0,v 0) ∈ ball x r ×ˢ ball x r from ⟨hu,hv⟩)
  have last := right_mem_Icc.mpr ht.1.le
  have ueq := th.ready.unique su (pu.restrict (Icc_subset_Icc_right ht.2.le)) iu.symm last
  have veq := th.ready.unique sv (pv.restrict (Icc_subset_Icc_right ht.2.le)) iv.symm last
  refine ballNorm_le (mul_nonneg pos.le (norm_nonneg _)) fun i j hj y hy => ?_
  rw [Pi.sub_apply,iteratedFDeriv_sub_apply
    (((th.smooth_last_slice su ht.1 tr).1.at_ball i hy).of_le (by simp))
    (((th.smooth_last_slice sv ht.1 tr).1.at_ball i hy).of_le (by simp)),ueq,veq]
  exact (bound i y (ball_subset_closedBall hy) j hj).trans
    (mul_le_mul_of_nonneg_right ((cost (mem_range_self i)).trans (le_max_right _ _)) (norm_nonneg _))

/-- No time-dependent assumptions on the neighbouring equilibria are needed. -/
theorem Theory.stationary_lipschitz (th : G.Theory) (hx : x ∈ G.U) (stat : G.velocity x = 0)
    (e : κ → W → F →L[ℝ] ℝ) (tr : ∀ i, ∀ y ∈ closedBall (0 : W) 1, G.Translates (e i) y)
    (k : ℕ) :
    ∃ r B : ℝ, 0 < r ∧ 0 < B ∧ ∀ z ∈ G.U, G.velocity z = 0 → ‖z-x‖ < r →
      ballNorm ((fun i y => e i y (G.ι z)) - (fun i y => e i y (G.ι x))) k ≤ B * ‖z-x‖ := by
  obtain ⟨T,hT,bounds⟩ := th.chart_lipschitz hx e tr
  obtain ⟨t,ht⟩ := nonempty_Ioo.mpr hT
  obtain ⟨r,B,hr,hB,cap⟩ := bounds t ht k
  have sol (u) (hu : u ∈ G.U) (zero : G.velocity u = 0) :
      G.Solution (fun _ => u) (Icc 0 t) :=
    ⟨continuousOn_const,fun _ _ => hu,fun _ _ => by rw [zero]; exact hasDerivWithinAt_const _ _ _⟩
  refine ⟨r,B,hr,hB,fun z hz zero near => ?_⟩
  exact cap (fun _ => z) (fun _ => x) (mem_ball.mpr (by rw [dist_eq_norm]; exact near))
    (mem_ball_self hr)
    (sol z hz zero) (sol x hx stat)

end PCF.ParabolicTheory.Operator
