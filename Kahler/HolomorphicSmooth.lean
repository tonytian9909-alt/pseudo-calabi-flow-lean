module

public import Kahler.AtlasSmooth
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.Linarith

/-! # Complex differentiability on open subsets of finite-dimensional spaces

A Schwarz estimate applied to a small translation difference controls
the change in the Fréchet derivative on the inner ball. This supplies
the continuous first derivative needed by the smoothness theorem.
-/
@[expose] public section
namespace Kahler
open Metric Set
open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  {U : Set E} {f : E → F}

theorem holomorphic_continuous_fderiv (op : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    ContinuousOn (fderiv ℂ f) U := by
  have := FiniteDimensional.proper ℂ E
  intro x hx
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hx)
  have hp := half_pos hr
  have inner : ball x (r/2) ⊆ closedBall x r :=
    (ball_subset_ball (half_le_self hr.le)).trans ball_subset_closedBall
  apply ContinuousAt.continuousWithinAt
  apply Metric.continuousAt_iff.mpr
  intro ε he
  obtain ⟨δ,hd,small⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall x r).uniformContinuousOn_of_continuous (hf.continuousOn.mono sub))
    (ε*(r/2)/2) (half_pos (mul_pos he hp))
  refine ⟨min (r/2) δ, lt_min hp hd, fun {y} hy => ?_⟩
  let a := y-x
  have dist_shift (z : E) : dist (z+a) z = dist y x := by
    rw [dist_self_add_left,dist_eq_norm]
  have shift (z : E) (hz : z ∈ ball x (r/2)) : z+a ∈ closedBall x r := by
    refine mem_closedBall.mpr ((dist_triangle _ z x).trans ?_)
    rw [dist_shift]
    exact (add_lt_add (lt_min_iff.mp hy).1 (mem_ball.mp hz)).le.trans_eq (add_halves r)
  let G := fun z => f (z+a)
  let D := G - f
  have bd (z : E) (hz : z ∈ ball x (r/2)) : ‖D z‖ < ε*(r/2)/2 := by
    rw [show D z = f (z+a) - f z from rfl, ← dist_eq_norm]
    exact small _ (shift z hz) _ (inner hz) ((dist_shift z).trans_lt (lt_min_iff.mp hy).2)
  have dg (z : E) (hz : z ∈ ball x (r/2)) : DifferentiableAt ℂ G z :=
    (differentiableAt_comp_add_right a).mpr (hf.differentiableAt (op.mem_nhds (sub (shift z hz))))
  have diff : DifferentiableOn ℂ D (ball x (r/2)) :=
    DifferentiableOn.sub (fun z hz => (dg z hz).differentiableWithinAt) (hf.mono (inner.trans sub))
  have maps : MapsTo D (ball x (r/2)) (closedBall (D x) (ε*(r/2)/2 + ‖D x‖)) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add_left (bd z hz).le _)
  have bound := Complex.norm_fderiv_le_div_of_mapsTo_ball diff maps hp
  have eq : fderiv ℂ D x = fderiv ℂ f y - fderiv ℂ f x := by
    rw [show D = (fun z => f (z+a)) - f from rfl,
      fderiv_sub (dg x (mem_ball_self hp)) (hf.differentiableAt (op.mem_nhds hx)),
      fderiv_comp_add_right, show x + a = y by simp [a]]
  rw [dist_eq_norm, ← eq]
  exact bound.trans_lt ((div_lt_iff₀ hp).mpr (by linarith only [bd x (mem_ball_self hp)]))

theorem smooth_of_complex_differentiable [CompleteSpace F] (op : IsOpen U)
    (hf : DifferentiableOn ℂ f U) : ContDiffOn ℂ ∞ f U := by
  apply holomorphic_smooth op
  exact (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) op).mpr
    ⟨hf, by simp, contDiffOn_zero.mpr (holomorphic_continuous_fderiv op hf)⟩

end Kahler
