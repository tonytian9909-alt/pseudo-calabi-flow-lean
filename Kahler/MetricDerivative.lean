module

public import Kahler.MetricBallNorm

/-! # Pointwise loss of two derivatives on an arbitrary chart

The chart need not contain a standard ball. The constant is the complex
dimension for the coordinate operator norm, independent of the order.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential.Represents
open ComplexHessian Filter
open scoped ContDiff Topology Matrix.Norms.Operator

variable {I κ X : Type*} [Fintype I] [DecidableEq I] [TopologicalSpace X]
  {a : ComplexCover I κ X} {u v : a.Potential} {φ : X → ℝ}

private theorem bound_second {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] G) {f : E → ℝ} {g : E → G}
    {x : E} {C : ℝ} (pos : 0 ≤ C) (cost : ∀ D, ‖L D‖ ≤ C * ‖D‖)
    (h : ContDiffAt ℝ ∞ f x) (germ : g =ᶠ[𝓝 x] L ∘ fderiv ℝ (fderiv ℝ f)) (k : ℕ) :
    ‖iteratedFDeriv ℝ k g x‖ ≤ C * ‖iteratedFDeriv ℝ (k+2) f x‖ := by
  have d := (h.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
  rw [(germ.iteratedFDeriv ℝ k).eq_of_nhds, L.iteratedFDeriv_comp_left d (by simp)]
  apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg pos (norm_nonneg _))
  intro v
  change ‖L (iteratedFDeriv ℝ k (fderiv ℝ (fderiv ℝ f)) x v)‖ ≤ _
  rw [mul_assoc]
  apply (cost _).trans
  have hD := (iteratedFDeriv ℝ k (fderiv ℝ (fderiv ℝ f)) x).le_opNorm v
  rw [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv] at hD
  exact mul_le_mul_of_nonneg_left hD pos

theorem metric_derivative (p : u.Represents v φ) (hf : a.SmoothScalar φ)
    {i : κ} {x : I → ℂ} (hx : x ∈ (a.e i).source) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (v.metric i - u.metric i) x‖ ≤
      (Fintype.card I : ℝ) * ‖iteratedFDeriv ℝ (k+2) (φ ∘ a.e i) x‖ := by
  refine bound_second (E := I → ℂ) (G := Matrix I I ℂ) fromRealSecond
    (Nat.cast_nonneg _) fromRealSecond_bound
    ((hf i).contDiffAt ((a.e i).open_source.mem_nhds hx)) ?_ k
  filter_upwards [(a.e i).open_source.mem_nhds hx] with y hy
  exact (p.gram hy).symm.trans (gram_eq_fromRealSecond
    (((hf i).contDiffAt ((a.e i).open_source.mem_nhds hy)).of_le (by simp)))

end Kahler.ComplexCover.Potential.Represents
