module

public import Kahler.ScalarHessian

/-! # Invariance under spatially constant changes of normalization -/
@[expose] public section
noncomputable section
namespace Kahler.ScalarHessian
open ComplexHessian

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (X Y : ι → E) (f : E → ℂ) (x : E) (c : ℂ)

theorem grad_add_const : grad X Y (fun y => f y + c) x = grad X Y f x := by
  funext i
  simp only [grad, dz, fderiv_add_const]

theorem lap_add_const [Fintype ι] (w : ι → ℝ) :
    lap X Y w (fun y => f y + c) x = lap X Y w f x := by
  have hd (i : ι) : dbar (X i) (Y i) (fun y => f y + c) = dbar (X i) (Y i) f := by
    funext y
    simp only [dbar, fderiv_add_const]
  simp only [lap, diag, metric, hd]

end Kahler.ScalarHessian
