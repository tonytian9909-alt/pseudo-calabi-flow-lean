module

public import Kahler.LeviUpperBound
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Local mean inequality for a subharmonic function on the plane

A smooth cutoff preserves the germ on the entire averaging disc. The
affine change of parameter contributes the squared complex norm, so
nonnegative Laplacian suffices even for the zero direction.
-/

@[expose] public section
namespace Kahler
open MeasureTheory Set Metric InnerProductSpace Laplacian
open scoped Topology

private theorem plane_trace_mul (H : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (v : ℂ) :
    H v v + H (Complex.I * v) (Complex.I * v) =
      ‖v‖ ^ 2 * (H 1 1 + H Complex.I Complex.I) := by
  have split (z : ℂ) : z.re • (1 : ℂ) + z.im • Complex.I = z := by
    simp only [Complex.real_smul, mul_one, Complex.re_add_im]
  have rot : (-v.im) • (1 : ℂ) + v.re • Complex.I = Complex.I * v := by
    simpa only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul,
      one_mul, zero_sub, zero_add] using split (Complex.I * v)
  calc
    _ = H (v.re • 1 + v.im • Complex.I) (v.re • 1 + v.im • Complex.I) +
        H ((-v.im) • 1 + v.re • Complex.I) ((-v.im) • 1 + v.re • Complex.I) := by
      rw [rot, split]
    _ = _ := by
      simp only [Complex.sq_norm, Complex.normSq_apply, map_add, map_smul,
        add_apply, smul_apply, smul_eq_mul]
      ring

/-- The plane Laplacian under an affine complex change of parameter. -/
theorem laplacian_complex_affine {u : ℂ → ℝ} (reg : ContDiff ℝ 2 u) (x v : ℂ) :
    Δ (fun z : ℂ => u (x + z • v)) 0 = ‖v‖ ^ 2 * Δ u x := by
  let L : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ).flip v
  let g (w : ℂ) := u (x + w)
  have hg : ContDiff ℝ 2 g := reg.comp (contDiff_const.add contDiff_id)
  change Δ (g ∘ L) 0 = _
  simp only [laplacian_eq_iteratedFDeriv_complexPlane,
    L.iteratedFDeriv_comp_right hg 0 (i := 2) (by norm_num), map_zero,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, g, iteratedFDeriv_comp_add_left,
    add_zero, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, L, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', one_mul]
  exact plane_trace_mul _ v

variable {u : ℂ → ℝ}

/-- Only the germ on the averaging disc needs to be subharmonic.
The larger disc supplies room to localize the twice differentiable function. -/
theorem le_closedBall_average_of_laplacian {x : ℂ} {r R : ℝ} (hr : 0 < r) (lt : r < R)
    (reg : ∀ z ∈ closedBall x R, ContDiffAt ℝ 2 u z)
    (lap : ∀ z ∈ closedBall x r, 0 ≤ Δ u z) :
    u x ≤ ⨍ z in closedBall x r, u z := by
  obtain ⟨s,rs,sR⟩ := exists_between lt
  let b : ContDiffBump x := ⟨s,R,hr.trans rs,sR⟩
  let g (y : ℂ) := b y * u y
  have sm : ContDiff ℝ 2 g := by
    refine contDiff_iff_contDiffAt.mpr fun y => ?_
    by_cases hy : y ∈ closedBall x R
    · exact b.contDiff.contDiffAt.mul (reg y hy)
    have out : y ∉ tsupport b := by rw [b.tsupport_eq]; exact hy
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp out] with z hz
    simp only [g, hz, Pi.zero_apply, zero_mul]
  have agree (y) (hy : y ∈ closedBall x r) : g =ᶠ[𝓝 y] u := by
    filter_upwards [b.eventuallyEq_one_of_mem_ball (closedBall_subset_ball rs hy)] with z hz
    simp only [g, hz, Pi.one_apply, one_mul]
  have mean := le_closedBall_average_of_line_laplacian volume (x := x) hr sm
    (fun y hy v => by
      rw [laplacian_complex_affine sm, (laplacian_congr_nhds (agree y hy)).eq_of_nhds]
      exact mul_nonneg (sq_nonneg _) (lap y hy))
  rw [(agree x (mem_closedBall_self hr.le)).eq_of_nhds, setAverage_eq,
    setIntegral_congr_fun measurableSet_closedBall (fun y hy => (agree y hy).eq_of_nhds)] at mean
  rwa [setAverage_eq]

/-- Local mass bound on the radius-three disc from a centre lower bound. -/
theorem disc_mass_le {B : ℝ}
    (reg : ∀ z ∈ closedBall (0 : ℂ) 4, ContDiffAt ℝ 2 u z)
    (lap : ∀ z ∈ closedBall (0 : ℂ) 4, 0 ≤ Δ u z)
    (low : -B ≤ u 0) :
    (∫ z in closedBall (0 : ℂ) 3, -u z) ≤ volume.real (closedBall (0 : ℂ) 3) * B := by
  have sub : closedBall (0 : ℂ) 3 ⊆ closedBall 0 4 := closedBall_subset_closedBall (by norm_num)
  have m := low.trans (le_closedBall_average_of_laplacian (r := 3) (by norm_num) (by norm_num)
    reg (fun z hz => lap z (sub hz)))
  have pos : 0 < volume.real (closedBall (0 : ℂ) 3) :=
    ENNReal.toReal_pos (measure_closedBall_pos _ _ (by norm_num)).ne' measure_closedBall_lt_top.ne
  rw [setAverage_eq, smul_eq_mul, le_inv_mul_iff₀ pos, mul_neg] at m
  rw [integral_neg]
  exact neg_le.mp m

end Kahler
