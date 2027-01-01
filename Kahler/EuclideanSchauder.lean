module

public import Kahler.HolderSpaces.LittleAlgebra
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Positivity

/-! # The whole-space estimate for autonomous real operators

The chart argument uses a spatial Hessian seminorm estimate at zero
initial data and common compact support. In Kahler.Lunardi this is
deduced from the Euclidean real-coordinate theorem by bounded
comparison and a fixed change of space coordinates.
-/
@[expose] public section
noncomputable section
namespace Kahler.Schauder
open Set Function Metric
open scoped Topology

abbrev Hess (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] :=
  W →L[ℝ] W →L[ℝ] ℝ

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {β : ℝ} {A : W → Hess W →L[ℝ] ℝ} {K D : Set W}

scoped instance hessGroup : NormedAddCommGroup (Hess W) := ContinuousLinearMap.toNormedAddCommGroup
scoped instance hessSpace : NormedSpace ℝ (Hess W) := ContinuousLinearMap.toNormedSpace

def Uniform (β : ℝ) (A : W → Hess W →L[ℝ] ℝ) : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∀ x, ∀ ξ : W →L[ℝ] ℝ, c * ‖ξ‖^2 ≤ A x (ξ.smulRight ξ)) ∧
  (∃ M : ℝ, 0 ≤ M ∧ (∀ x, ‖A x‖ ≤ M) ∧ ∀ x y, ‖A x - A y‖ ≤ M * dist x y ^ β)

theorem Uniform.continuous (ha : Uniform β A) (hp : 0 < β) : Continuous A := by
  obtain ⟨M,_,_,diff⟩ := ha.2
  refine continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr fun ε he => ?_
  have cont : Continuous (fun y => M * dist y x ^ β) :=
    continuous_const.mul ((continuous_id.dist continuous_const).rpow_const (fun _ => .inr hp.le))
  have lim : Filter.Tendsto (fun y => M * dist y x ^ β) (𝓝 x) (𝓝 0) := by
    simpa [Real.zero_rpow hp.ne'] using cont.tendsto x
  filter_upwards [lim.eventually (gt_mem_nhds he)] with y hy
  rw [dist_eq_norm]
  exact (diff y x).trans_lt hy

structure Cauchy (A : W → Hess W →L[ℝ] ℝ) (v f : ℝ → W → ℝ) : Prop where
  compact : ∃ K : Set W, IsCompact K ∧
    ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∉ K, v t x = 0 ∧ f t x = 0
  cont : ContinuousOn (uncurry v) (Icc 0 1 ×ˢ univ)
  source : ContinuousOn (uncurry f) (Icc 0 1 ×ˢ univ)
  initial : v 0 = 0
  spatial : ∀ t ∈ Icc (0:ℝ) 1, ContDiff ℝ 2 (v t)
  hessian : ContinuousOn (fun z : ℝ × W => fderiv ℝ (fderiv ℝ (v z.1)) z.2) (Icc 0 1 ×ˢ univ)
  equation : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, HasDerivWithinAt (fun s => v s x)
    (A x (fderiv ℝ (fderiv ℝ (v t)) x) + f t x) (Icc 0 1) t

/-- The equation recovers joint continuity of the time derivative, with
one-sided derivatives at both ends of the time interval. -/
theorem Cauchy.continuous_timeDerivative {v f : ℝ → W → ℝ} (p : Cauchy A v f)
    (hp : 0 < β) (ha : Uniform β A) :
    ContinuousOn (fun z : ℝ × W => derivWithin (fun s => v s z.2) (Icc 0 1) z.1)
      (Icc 0 1 ×ˢ univ) := by
  refine ((((ha.continuous hp).comp continuous_snd).continuousOn.clm_apply p.hessian).add
    p.source).congr fun z hz => ?_
  exact (p.equation z.1 hz.1 z.2).derivWithin (uniqueDiffOn_Icc_zero_one z.1 hz.1)

/-- A real vector space of finite dimension can use any equivalent norm.
No time Hölder seminorm occurs in the bound for the forcing. -/
def WholeSpace (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] (β : ℝ) : Prop :=
  ∀ A : W → Hess W →L[ℝ] ℝ, Uniform β A → ∃ C : ℝ, 0 ≤ C ∧
    ∀ v f, Cauchy A v f → ∀ B : ℝ, 0 ≤ B →
    (∀ t ∈ Icc (0:ℝ) 1, ∀ x, ‖f t x‖ ≤ B) →
    (∀ t ∈ Icc (0:ℝ) 1, ∀ x y, ‖f t x - f t y‖ ≤ dist x y ^ β * B) →
    ∀ t ∈ Icc (0:ℝ) 1, ∀ x y,
      ‖fderiv ℝ (fderiv ℝ (v t)) x - fderiv ℝ (fderiv ℝ (v t)) y‖ ≤ dist x y ^ β * (C*B)

omit [NormedSpace ℝ W] in
/-- Functions vanishing off the fixed interior support can be estimated
on D alone. The factor for crossing the boundary is chosen once. -/
theorem extension_bound [CompactSpace ↥D] (hp : 0 < β) (hk : IsCompact K) (sub : K ⊆ interior D) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (g : W → ℝ) (p : Little.Space β ↥D ℝ),
      (∀ x : D, g x = Little.ev x p) → (∀ x ∉ K, g x = 0) →
      (∀ x, ‖g x‖ ≤ ‖p‖) ∧ ∀ x y, ‖g x - g y‖ ≤ dist x y ^ β * (L*‖p‖) := by
  obtain ⟨r,hr,inside⟩ := hk.exists_thickening_subset_open isOpen_interior sub
  let L := max 1 (r^β)⁻¹
  have le : 1 ≤ L := le_max_left _ _
  refine ⟨L,le,fun g p eq out => ?_⟩
  have b (x : W) : ‖g x‖ ≤ ‖p‖ := by
    by_cases hx : x ∈ D
    · rw [eq ⟨x,hx⟩]
      exact Little.norm_ev_le p _
    rw [out x (fun h => hx (interior_subset (sub h))),norm_zero]
    exact norm_nonneg _
  have off (x y : W) (_hx : x ∈ D) (hy : y ∉ D) :
      ‖g x - g y‖ ≤ dist x y ^ β * (L*‖p‖) := by
    rw [out y (fun h => hy (interior_subset (sub h))),sub_zero]
    by_cases h : x ∈ K
    · have d : r ≤ dist x y := le_of_not_gt fun lt => hy (interior_subset (inside
        (mem_thickening_iff.mpr ⟨x,h,by rwa [dist_comm]⟩)))
      apply (b _).trans
      rw [← mul_assoc]
      apply le_mul_of_one_le_left (norm_nonneg _)
      exact (mul_inv_cancel₀ (Real.rpow_pos_of_pos hr β).ne').symm.le.trans
        (mul_le_mul (Real.rpow_le_rpow hr.le d hp.le) (le_max_right _ _) (by positivity)
          (by positivity))
    rw [out x h,norm_zero]
    have := zero_le_one.trans le
    positivity
  refine ⟨b,fun x y => ?_⟩
  by_cases hx : x ∈ D
  · by_cases hy : y ∈ D
    · rw [eq ⟨x,hx⟩,eq ⟨y,hy⟩]
      exact (Little.norm_sub_le p ⟨x,hx⟩ ⟨y,hy⟩).trans
        (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _) le)
          (Real.rpow_nonneg dist_nonneg _))
    exact off x y hx hy
  by_cases hy : y ∈ D
  · rw [norm_sub_rev,dist_comm]
    exact off y x hy hx
  rw [out x (fun h => hx (interior_subset (sub h))),
    out y (fun h => hy (interior_subset (sub h))),sub_self,norm_zero]
  have := zero_le_one.trans le
  positivity

end Kahler.Schauder
