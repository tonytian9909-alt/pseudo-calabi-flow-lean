module

public import Kahler.TensorDerivative
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
import Mathlib.Tactic.NormNum

/-! # Covariant derivatives commute with pullback

The ordinary derivative of a pullback differentiates each tangent vector
once. The change law of the connections cancels these second derivatives
of the coordinate map. All identities are local, and the differential
of the map need not be invertible.
-/
@[expose] public section
namespace Kahler.Covariant
open Filter ContinuousMultilinearMap
open scoped Topology ContDiff TensorNorms

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ}
  {Γ : E → E →L[ℝ] E →L[ℝ] E} {Δ : F → F →L[ℝ] F →L[ℝ] F}
  {S : E → Tensor E m} {T : F → Tensor F m} {f : E → F} {x : E}

/-- Ordinary differentiation on fixed arguments, before correcting for the connection. -/
theorem fderiv_pullback (hf : ContDiffAt ℝ 2 f x) (dT : DifferentiableAt ℝ T (f x))
    (pull : ∀ᶠ y in 𝓝 x, ∀ v, S y v = T (f y) (fderiv ℝ f y ∘ v))
    (u : E) (v : Fin m → E) :
    fderiv ℝ S x u v = fderiv ℝ T (f x) (fderiv ℝ f x u) (fderiv ℝ f x ∘ v) +
      ∑ i, T (f x) (Function.update (fderiv ℝ f x ∘ v) i (fderiv ℝ (fderiv ℝ f) x u (v i))) := by
  have eq : S =ᶠ[𝓝 x] fun y =>
      (T ∘ f) y |>.compContinuousLinearMap (fun _ => fderiv ℝ f y) :=
    pull.mono fun _ h => ContinuousMultilinearMap.ext h
  have df := hf.differentiableAt (by norm_num)
  have ddf := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [eq.fderiv_eq, fderiv_continuousMultilinearMapCompContinuousLinearMap
    (F := fun _ : Fin m => E) (G := fun _ => F) (g := fun _ => fderiv ℝ f)
    (dT.comp x df) (fun _ => ddf), fderiv_comp x dT df]
  simp only [add_apply, ContinuousLinearMap.comp_apply, compContinuousLinearMapL_apply,
    compContinuousLinearMap_apply, fderivCompContinuousLinearMap_apply,
    ContinuousLinearMap.pi_apply, Function.comp_apply]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => congrArg (T (f x)) (funext fun j => ?_))
  exact Function.apply_update (fun k (L : E →L[ℝ] F) => L (v k))
    (fun _ => fderiv ℝ f x) i (fderiv ℝ (fderiv ℝ f) x u) j

/-- For one derivative the connection law is required only at the base point. -/
theorem derivative_pullback (hf : ContDiffAt ℝ 2 f x) (dT : DifferentiableAt ℝ T (f x))
    (pull : ∀ᶠ y in 𝓝 x, ∀ v, S y v = T (f y) (fderiv ℝ f y ∘ v))
    (law : ∀ u v, fderiv ℝ f x (Γ x u v) =
      fderiv ℝ (fderiv ℝ f) x u v + Δ (f x) (fderiv ℝ f x u) (fderiv ℝ f x v))
    (w : Fin (m+1) → E) :
    derivative Γ S x w = derivative Δ T (f x) (fderiv ℝ f x ∘ w) := by
  rw [derivative_apply, derivative_apply, fderiv_pullback hf dT pull]
  simp_rw [pull.self_of_nhds, Function.comp_update, law, map_update_add]
  rw [Finset.sum_add_distrib, ← sub_sub, add_sub_cancel_right]
  rfl

theorem iterated_smoothAt (dΓ : ContDiffAt ℝ ∞ Γ x) (dS : ContDiffAt ℝ ∞ S x)
    (k : ℕ) : ContDiffAt ℝ ∞ (iterated Γ S k) x := by
  induction k with
  | zero => exact dS
  | succ k ih =>
    have h := ((correction E (m+k)).contDiff.contDiffAt.comp x dΓ).clm_apply ih
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+k+1) => E) ℝ).symm.contDiff
      |>.contDiffAt.comp x ((ih.fderiv_right (by simp)).sub h)

/-- A twice differentiable change of variables preserving the connections
pulls back every iterated covariant derivative of a smooth target tensor. -/
theorem iterated_pullback (hf : ContDiffAt ℝ 2 f x)
    (dΔ : ContDiffAt ℝ ∞ Δ (f x)) (dT : ContDiffAt ℝ ∞ T (f x))
    (pull : ∀ᶠ y in 𝓝 x, ∀ v, S y v = T (f y) (fderiv ℝ f y ∘ v))
    (law : ∀ᶠ y in 𝓝 x, ∀ u v, fderiv ℝ f y (Γ y u v) =
      fderiv ℝ (fderiv ℝ f) y u v + Δ (f y) (fderiv ℝ f y u) (fderiv ℝ f y v))
    (k : ℕ) (w : Fin (m+k) → E) :
    iterated Γ S k x w = iterated Δ T k (f x) (fderiv ℝ f x ∘ w) := by
  suffices h : ∀ᶠ y in 𝓝 x, ∀ v, iterated Γ S k y v =
      iterated Δ T k (f y) (fderiv ℝ f y ∘ v) from h.self_of_nhds w
  clear w
  induction k with
  | zero => exact pull
  | succ k ih =>
    have reg := (iterated_smoothAt dΔ dT k).of_le (m := 1) (by simp)
    filter_upwards [hf.eventually (by simp), hf.continuousAt.eventually (reg.eventually (by simp)),
      ih.eventually_nhds, law] with y dy dt p c
    exact derivative_pullback dy (dt.differentiableAt one_ne_zero) p c

end Kahler.Covariant
