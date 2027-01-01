module

public import Kahler.CauchyGreen
public import Kahler.CoordinateCutoff
public import Kahler.LocalDolbeault
import Mathlib.Tactic.Linarith

/-! # Local solution of a single antiholomorphic equation

On a ball of radius 2R about a, the extended datum has the prescribed
transverse equations. The circle integral has radius R and the output
is used only on the ball of radius R/4. This leaves room for a cutoff
in just the active coordinate, supported at distance at most R/2.
-/
@[expose] public section
namespace Kahler.ComplexCoordinates
open ComplexHessian Set Filter Metric
open scoped ContDiff Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a z : ι → ℂ} {R : ℝ}
local notation "W" => (ι → ℂ)

theorem norm_circleShift (i : ι) (r t : ℝ) : ‖circleShift i r t‖ = |r| := by
  simp [circleShift,X,norm_smul,Pi.norm_single]

theorem circleShift_inside (i : ι) (hz : z ∈ ball a (R/4)) {r : ℝ} (hr : r ∈ Icc 0 R)
    (t : ℝ) : z + circleShift i r t ∈ ball a (2*R) := by
  have h := dist_triangle (z + circleShift i r t) z a
  rw [dist_eq_norm _ z,add_sub_cancel_left,norm_circleShift,abs_of_nonneg hr.1] at h
  rw [mem_ball] at hz ⊢
  linarith [hr.1,hr.2]

theorem circleShift_outside (i : ι) (hz : z ∈ ball a (R/4)) (t : ℝ) :
    R/2 ≤ dist ((z + circleShift i R t) i) (a i) := by
  have h := dist_triangle ((z + circleShift i R t) i) (a i) (z i)
  rw [dist_eq_norm, Pi.add_apply,add_sub_cancel_left] at h
  have e : ‖circleShift i R t i‖ = |R| := by simp [circleShift,X]
  rw [e] at h
  rw [Pi.add_apply]
  linarith [le_abs_self R,dist_le_pi_dist a z i,dist_comm a z,mem_ball.mp hz,dist_nonneg (x := z) (y := a)]

theorem cauchyGreen_preserves {g : W → ℂ} (s : ContDiff ℝ ∞ g) (i j : ι) (hr : 0 < R)
    (zero : ∀ y ∈ ball a (2*R), dbar (X j) (Y j) g y = 0)
    (hz : z ∈ ball a (R/4)) :
    dbar (X j) (Y j) (cauchyGreen i R g) z = 0 := by
  rw [dbar_cauchyGreen s i j hr.le, cauchyGreen]
  have eq (r : ℝ) (h : r ∈ Set.uIcc 0 R) : cauchyAngular (dbar (X j) (Y j) g) i z r = 0 := by
    rw [uIcc_of_le hr.le] at h
    simp only [cauchyAngular,cauchyIntegrand,zero _ (circleShift_inside i hz h _),mul_zero,
      intervalIntegral.integral_zero]
  rw [intervalIntegral.integral_congr (g := fun _ => 0) eq,
    intervalIntegral.integral_zero,mul_zero]

/-- One coordinate equation with preservation of every prescribed
transverse equation. The finite induction uses only this interface. -/
theorem partialDbarSolver (ι : Type*) [Fintype ι] [DecidableEq ι] : PartialDbarSolver ι := by
  intro U a g i S op ha reg hi zero
  obtain ⟨G,s,eq⟩ := extend_smooth_germ op ha reg
  have h : ∀ᶠ z in 𝓝 a, z ∈ U ∧ G =ᶠ[𝓝 z] g := (op.eventually_mem ha).and eq.eventuallyEq_nhds
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp h
  let R := r/2
  have pos : 0 < R := half_pos hr
  have inner : 0 < R/4 := by positivity
  have mem (z) (hz : z ∈ ball a (2*R)) : z ∈ U ∧ G =ᶠ[𝓝 z] g :=
    sub (by rwa [show 2*R = r by unfold R; linarith] at hz)
  have sm : ball a (R/4) ⊆ ball a (2*R) := ball_subset_ball (by linarith)
  let b : ContDiffBump (a i) := ⟨R/4,R/2,inner,by linarith⟩
  let χ := fun z => (b z : ℂ)
  have db : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp b.contDiff
  let F := fun z : ι → ℂ => χ (z i) * G z
  have df : ContDiff ℝ ∞ F := (db.comp (contDiff_apply ℝ (fun _ : ι => ℂ) i)).mul s
  refine ⟨ball a (R/4),cauchyGreen i R F,isOpen_ball,mem_ball_self inner,
    fun z hz => (mem z (sm hz)).1,(smooth_cauchyGreen df i R).contDiffOn,?_,?_⟩
  · intro z hz
    have boundary (t : ℝ) : F (z + circleShift i R t) = 0 := by
      simp only [F,χ,b.zero_of_le_dist (circleShift_outside i hz t),Complex.ofReal_zero,zero_mul]
    have close : dist (z i) (a i) ≤ b.rIn :=
      (dist_le_pi_dist z a i).trans (mem_ball.mp hz).le
    rw [cauchyGreen_solves df i pos z boundary]
    simp only [F,χ,b.one_of_mem_closedBall close,Complex.ofReal_one,one_mul,
      (mem z (sm hz)).2.self_of_nhds]
  · intro z hz j hj
    refine cauchyGreen_preserves df i j pos ?_ hz
    intro y hy
    obtain ⟨inh,agree⟩ := mem y hy
    have ne : j ≠ i := by rintro rfl; exact hi hj
    exact (dbar_coordinate_mul ne (db.differentiable (by simp) (y i))
      (s.differentiable (by simp) y)).trans (by rw [dbar_congr _ _ agree,zero y inh j hj,mul_zero])

end Kahler.ComplexCoordinates
