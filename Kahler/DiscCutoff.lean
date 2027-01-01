module

public import Kahler.DiscParts
public import Kahler.LogKernelLaplacian
import Kahler.Bochner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A compactly supported logarithmic kernel

For poles in the unit disc the cutoff error is uniformly bounded,
including as the regularization scale goes to zero. On the disc
of radius r centered at the pole the real Laplacian is at least
1 / (2 r²).
-/
@[expose] public section
noncomputable section
namespace Kahler.Disc
open MeasureTheory Metric Set InnerProductSpace Laplacian Filter
open scoped Topology

def cutoff : ContDiffBump (0 : ℂ) := ⟨2,3,by norm_num,by norm_num⟩

theorem support_cutoff : tsupport cutoff = closedBall (0 : ℂ) 3 := cutoff.tsupport_eq

def test (x : ℂ) (r : ℝ) : ℂ → ℝ := cutoff * logKernel x (r^2)

variable {x y : ℂ} {r : ℝ}

theorem test_smooth (x : ℂ) (hr : 0 < r) : ContDiff ℝ 2 (test x r) :=
  cutoff.contDiff.mul ((logKernel_smooth x (sq_pos_of_pos hr)).of_le (by simp))

theorem support_test (x : ℂ) (r : ℝ) : tsupport (test x r) ⊆ closedBall (0 : ℂ) 3 :=
  tsupport_mul_subset_left.trans support_cutoff.subset

private theorem laplacian_inside (x : ℂ) (hr : 0 < r) (hy : ‖y‖ < 2) :
    Δ (test x r) y = 2 * r^2 / (‖x-y‖^2 + r^2)^2 := by
  have e : test x r =ᶠ[𝓝 y] logKernel x (r^2) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hy)] with z hz
    exact congrArg (· * logKernel x (r^2) z)
      (cutoff.one_of_mem_closedBall (ball_subset_closedBall hz)) |>.trans (one_mul _)
  exact (laplacian_congr_nhds e).eq_of_nhds.trans (logKernel_laplacian x y (sq_pos_of_pos hr))

theorem laplacian_near (hx : x ∈ closedBall (0 : ℂ) 1) (hr : 0 < r) (small : r < 1)
    (hy : y ∈ closedBall x r) : 1/(2*r^2) ≤ Δ (test x r) y := by
  have d : ‖x-y‖ ≤ r := by rw [← dist_eq_norm,dist_comm]; exact mem_closedBall.mp hy
  have near : ‖y‖ < 2 := by
    have m := norm_sub_le x (x-y)
    rw [sub_sub_cancel] at m
    linarith only [m,d,small,mem_closedBall_zero_iff.mp hx]
  rw [laplacian_inside x hr near,div_le_div_iff₀ (by positivity) (by positivity)]
  have up := pow_le_pow_left₀ (norm_nonneg _) d 2
  nlinarith only [pow_le_pow_left₀ (show 0 ≤ ‖x-y‖^2+r^2 by positivity) (add_le_add_left up (r^2)) 2]


private theorem laplacian_outside (hx : x ∈ closedBall (0 : ℂ) 1)
    (hy : y ∈ closedBall (0 : ℂ) 3) (far : 2 ≤ ‖y‖) (hr : 0 < r) (small : r < 1)
    {D : ℝ} (hD : 0 ≤ D) (d : ‖fderiv ℝ cutoff y‖ ≤ D) (l : |Δ (cutoff : ℂ → ℝ) y| ≤ D) :
    -(13 * D) ≤ Δ (test x r) y := by
  have lo : 1 ≤ ‖x-y‖ := by
    have t := norm_sub_le x (x-y)
    rw [sub_sub_cancel] at t
    linarith only [mem_closedBall_zero_iff.mp hx,far,t]
  have hi : ‖x-y‖ ≤ 4 := (norm_sub_le x y).trans (by
    linarith only [mem_closedBall_zero_iff.mp hx,mem_closedBall_zero_iff.mp hy])
  let g := logKernel x (r^2)
  have pos := sq_pos_of_pos hr
  have cap : |g y| ≤ 9 := by
    have b : 1 ≤ ‖x-y‖^2 + r^2 := by nlinarith
    change |Real.log (‖x-y‖^2+r^2)/2| ≤ 9
    rw [abs_of_nonneg (div_nonneg (Real.log_nonneg b) (by norm_num))]
    have u := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le b)
    nlinarith
  have err : -(9 * D) ≤ g y * Δ (cutoff : ℂ → ℝ) y := by
    apply (abs_le.mp _).1
    rw [abs_mul]
    exact mul_le_mul cap l (abs_nonneg _) (by norm_num)
  have pairing (v : ℂ) (hv : ‖v‖ = 1) :
      -D ≤ fderiv ℝ cutoff y v * fderiv ℝ g y v := by
    apply (abs_le.mp _).1
    rw [abs_mul]
    have a := (fderiv ℝ cutoff y).le_opNorm v
    have b := (fderiv ℝ g y).le_opNorm v
    rw [hv,mul_one,Real.norm_eq_abs] at a b
    exact (mul_le_mul (a.trans d) (b.trans (logKernel_fderiv_le pos lo))
      (abs_nonneg _) hD).trans (mul_one D).le
  have lap : 0 ≤ cutoff y * Δ g y := by
    rw [logKernel_laplacian x y pos]
    exact mul_nonneg cutoff.nonneg (by positivity)
  have formula := Local.laplacian_mul Complex.orthonormalBasisOneI
    (cutoff.contDiffAt (x := y)) ((logKernel_smooth x pos).of_le (by simp)).contDiffAt
  change _ ≤ Δ (fun z => cutoff z * g z) y
  simp only [Local.lap,Local.pair,Fin.sum_univ_two] at formula
  have p (i : Fin 2) := pairing _ (Complex.orthonormalBasisOneI.norm_eq_one i)
  unfold g at lap err p ⊢
  linarith only [formula,lap,err,p 0,p 1]


/-- One bound for all scales and all poles. -/
theorem bounds : ∃ D : ℝ, 0 < D ∧ ∀ y ∈ closedBall (0 : ℂ) 3,
    |Δ (cutoff : ℂ → ℝ) y| ≤ D ∧ ∀ x ∈ closedBall (0 : ℂ) 1,
      ∀ r : ℝ, 0 < r → r < 1 → -D ≤ Δ (test x r) y := by
  have K := isCompact_closedBall (0 : ℂ) 3
  obtain ⟨A,f⟩ := K.exists_bound_of_continuousOn
    (cutoff.contDiff (n := 1) |>.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨L,l⟩ := K.exists_bound_of_continuousOn
    (continuousOn_disc_laplacian (u := cutoff) fun _ _ => cutoff.contDiffAt)
  let D := max 1 (max A L)
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨13*D,by positivity,fun y hy => ?_⟩
  have a : ‖fderiv ℝ cutoff y‖ ≤ D := (f y hy).trans
    ((le_max_left A L).trans (le_max_right _ _))
  have b : |Δ (cutoff : ℂ → ℝ) y| ≤ D := by
    rw [← Real.norm_eq_abs]
    exact (l y hy).trans ((le_max_right A L).trans (le_max_right _ _))
  refine ⟨by linarith only [b,hD],fun x hx r hr small => ?_⟩
  rcases lt_or_ge ‖y‖ 2 with near | far
  · rw [laplacian_inside x hr near]
    exact (neg_nonpos.mpr (by positivity)).trans (by positivity)
  · exact laplacian_outside hx hy far hr small hD.le a b

end Kahler.Disc
