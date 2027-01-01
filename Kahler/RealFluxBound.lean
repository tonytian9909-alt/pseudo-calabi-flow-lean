module

public import Kahler.RealFlux
import Mathlib.Tactic.Ring

/-! # Local bounds for the real components of a complex flux

One component only uses one matrix entry and two real directions.
The two factors of one half come from the antiholomorphic derivative
and the real flux projection, respectively.
-/
@[expose] public section
namespace Kahler

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem ComplexHessian.norm_dbar_real_le (X Y : E) {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) :
    ‖dbar X Y (fun y => (f y : ℂ)) x‖ ≤ (‖X‖ + ‖Y‖) / 2 * ‖fderiv ℝ f x‖ := by
  have h (v : E) : fderiv ℝ (fun y => (f y : ℂ)) x v = (fderiv ℝ f x v : ℂ) :=
    DFunLike.congr_fun (Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv v
  rw [dbar,h,h,norm_div,Complex.norm_ofNat]
  refine (div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real]
  refine (div_le_div_of_nonneg_right (add_le_add ((fderiv ℝ f x).le_opNorm X)
    ((fderiv ℝ f x).le_opNorm Y)) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  ring

namespace RealFlux

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem abs_components_le (B : ι → ι → E → ℂ) (k : Index ι) (x : E) :
    |components B k x| ≤ ‖B k.1 k.2.1 x‖ / 2 := by
  unfold components
  split <;> rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  · exact div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) (by norm_num)
  · exact div_le_div_of_nonneg_right (Complex.abs_im_le_norm _) (by norm_num)

variable (X Y : ι → E) {D : Set E} {C : E → Matrix ι ι ℂ}

/-- No finite-dimensionality or matrix invertibility is needed. -/
theorem components_bound (k : Index ι) {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) :
    |components (coeff X Y C (fun y => (f y : ℂ))) k x| ≤
      ‖C x k.1 k.2.1‖ * (‖X k.1‖ + ‖Y k.1‖) / 4 * ‖fderiv ℝ f x‖ := by
  refine (abs_components_le _ _ _).trans ?_
  rw [coeff,norm_mul]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (ComplexHessian.norm_dbar_real_le (X k.1) (Y k.1) hf) (norm_nonneg _))
    (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  ring

/-- Choose the constant before the scalar test, even on an empty compact set. -/
theorem exists_components_bound (hd : IsCompact D)
    (hc : ∀ j i, ContinuousOn (fun y => C y j i) D) (k : Index ι) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (f : E → ℝ) (x : E), x ∈ D → DifferentiableAt ℝ f x →
      |components (coeff X Y C (fun y => (f y : ℂ))) k x| ≤ A * ‖fderiv ℝ f x‖ := by
  obtain ⟨M,cap⟩ := hd.exists_bound_of_continuousOn (hc k.1 k.2.1)
  refine ⟨max 0 M * (‖X k.1‖ + ‖Y k.1‖) / 4, by positivity, fun f x hx df => ?_⟩
  refine (components_bound X Y k df).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((cap x hx).trans (le_max_right 0 M)) (add_nonneg (norm_nonneg _) (norm_nonneg _))) (by norm_num)

end RealFlux
end Kahler
