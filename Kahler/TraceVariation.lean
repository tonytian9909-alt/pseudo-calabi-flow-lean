module

public import Kahler.MetricHessian
import Mathlib.Tactic.NormNum

/-! # Mixed trace in a normal frame

Only one of the two matrices has vanishing first derivatives. The
second derivatives of this factor are essential in the curvature term.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexHessian
open Matrix MatrixCalculus Filter
open scoped Matrix.Norms.Operator Topology

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {f g : E → Matrix ι ι ℂ} {x : E} (X Y : ι → E)

theorem metric_trace (hg : ContDiffAt ℝ 2 g x) (k : ι) :
    metric X Y (fun y => (g y).trace) k k x = (mixedMat X Y k g x).trace := by
  have h : dbar (X k) (Y k) (fun y => (g y).trace) =ᶠ[𝓝 x]
      (fun y => (barMat X Y k g y).trace) := by
    filter_upwards [hg.eventually (by simp)] with y hy
    rw [dbar_eq]
    exact trace_dir _ _ _ (hy.differentiableAt (by norm_num))
  have hb : ContDiffAt ℝ 1 (barMat X Y k g) x :=
    contDiff_direction _ _ _ hg (by norm_num)
  rw [metric, dz_congr _ _ h, dz_eq]
  exact trace_dir _ _ _ (hb.differentiableAt one_ne_zero)

variable [DecidableEq ι]

/-- The two cross terms in ∂∂̄(gf) retain the matrix order of g and f. -/
theorem mixedMat_mul (hg : ContDiffAt ℝ 2 g x) (hf : ContDiffAt ℝ 2 f x) (k : ι) :
    mixedMat X Y k (fun y => g y * f y) x =
      mixedMat X Y k g x * f x + barMat X Y k g x * zMat X Y k f x +
      (zMat X Y k g x * barMat X Y k f x + g x * mixedMat X Y k f x) := by
  have hg₁ := hg.differentiableAt (by norm_num)
  have hf₁ := hf.differentiableAt (by norm_num)
  have hg₂ := (contDiff_direction (X k) (Y k) Complex.I hg (m := 1)
    (by norm_num)).differentiableAt one_ne_zero
  have hf₂ := (contDiff_direction (X k) (Y k) Complex.I hf (m := 1)
    (by norm_num)).differentiableAt one_ne_zero
  have eq : barMat X Y k (fun y => g y * f y) =ᶠ[𝓝 x]
      (fun y => barMat X Y k g y * f y + g y * barMat X Y k f y) := by
    filter_upwards [hg.eventually (by simp), hf.eventually (by simp)] with y hy hy'
    exact direction_mul _ _ _ (hy.differentiableAt (by norm_num))
      (hy'.differentiableAt (by norm_num))
  unfold mixedMat zMat
  unfold barMat at eq ⊢
  rw [direction_congr _ _ _ eq,
    direction_add _ _ _ (hg₂.fun_mul hf₁) (hg₁.fun_mul hf₂),
    direction_mul _ _ _ hg₂ hf₁, direction_mul _ _ _ hg₁ hf₂]

/-- ∂∂̄(gf) at a point where f equals the identity and has zero first derivatives. -/
theorem mixedMat_mul_normal (hg : ContDiffAt ℝ 2 g x) (hf : ContDiffAt ℝ 2 f x)
    (k : ι) (h₀ : f x = 1) (hz : zMat X Y k f x = 0) (hb : barMat X Y k f x = 0) :
    mixedMat X Y k (fun y => g y * f y) x =
      mixedMat X Y k g x + g x * mixedMat X Y k f x := by
  rw [mixedMat_mul X Y hg hf k, h₀, hz, hb, mul_one, mul_zero, mul_zero, add_zero, zero_add]

end Kahler.ComplexHessian
