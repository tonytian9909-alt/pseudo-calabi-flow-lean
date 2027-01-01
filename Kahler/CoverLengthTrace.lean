module

public import Kahler.CoverLength
public import Kahler.CoverTrace
import Kahler.RelativeBochner

/-! # Comparing gradient lengths by the relative trace

The normal frame of u diagonalizes k. Each inverse eigenvalue of k
is at most trₖ u, so the same comparison works for every scalar
function. Swapping the metrics gives the reverse comparison used
between (4.20) and (4.23) of Tian–Zheng.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open ScalarHessian

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X}

theorem continuous_trace_frame (u k : a.Potential) :
    Continuous (fun x => Wedge.trace (u.frame k x).w) :=
  (u.continuous_frame_T k).congr fun x => congrArg Complex.re (u.frame k x).value

theorem length_sq_le_trace (k u : a.Potential) (g : X → ℝ) (x : X) :
    (k.length g x)^2 ≤ Wedge.trace (u.frame k x).w * (u.length g x)^2 := by
  let s := u.frame k x
  rw [u.length_moving k, u.length_reference k, MovingSlice.frameLength, MovingSlice.frameLength,
    Real.sq_sqrt (gradientSquare_nonneg _ _ _ s.w_nonneg _ _),
    Real.sq_sqrt (gradientSquare_nonneg _ _ _ s.reference.w_nonneg _ _)]
  simp only [gradientSquare, Wedge.metric, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc, real_inner_self_eq_norm_sq]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have le : s.w i ≤ Wedge.trace s.w :=
    Finset.single_le_sum (f := s.w) (fun j _ => s.w_nonneg j) (Finset.mem_univ i)
  simpa only [NormalPair.w, NormalPair.reference, inv_one, mul_one] using le

/-- Young's inequality with the scale on the reference gradient energy. -/
theorem two_mul_length_le_trace_add (k u : a.Potential) (g : X → ℝ) (x : X)
    {r : ℝ} (hr : 0 ≤ r) :
    2 * (Real.sqrt r * k.length g x) ≤ Wedge.trace (u.frame k x).w + r * (u.length g x)^2 := by
  have tr : 0 ≤ Wedge.trace (u.frame k x).w :=
    Finset.sum_nonneg fun i _ => (u.frame k x).w_nonneg i
  apply two_mul_le_add_of_sq_le_mul tr (mul_nonneg hr (sq_nonneg _))
  rw [mul_pow, Real.sq_sqrt hr, mul_left_comm _ r]
  exact mul_le_mul_of_nonneg_left (k.length_sq_le_trace u g x) hr

theorem length_le_trace_add (k u : a.Potential) (g : X → ℝ) (x : X) {r : ℝ} (hr : 0 ≤ r) :
    Real.sqrt r * k.length g x ≤ Wedge.trace (u.frame k x).w + r * (u.length g x)^2 :=
  (le_mul_of_one_le_left (mul_nonneg (Real.sqrt_nonneg r) (k.length_nonneg g x))
    one_le_two).trans (k.two_mul_length_le_trace_add u g x hr)

end Kahler.ComplexCover.Potential
