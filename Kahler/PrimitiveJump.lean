module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Holomorphic differences of local primitives

With `dᶜ f(v) = -df(i v)/2` the real primitive is `dg + dᶜ f`.
Agreement of the primitives gives `2 dΔg(v) = dΔf(i v)` on overlaps.
The imaginary part of the complex-linear extension of `dΔf` is therefore
`-2 dΔg`. The argument is pointwise and uses only first derivatives.
-/
@[expose] public section
namespace Kahler.ComplexCoordinates
open Complex (I)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {z : E} {f g : E → ℝ}

/-- The complex derivative is the unique complex-linear extension
whose real part is the differential of the real potential. -/
theorem primitive_derivative (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (conj : ∀ v, 2 * fderiv ℝ g z v = fderiv ℝ f z (I • v)) :
    HasFDerivAt (fun w => (f w : ℂ) - 2 * I * (g w : ℂ))
      (StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ f z)) z := by
  have df := Complex.ofRealCLM.hasFDerivAt.comp z hf.hasFDerivAt
  have dg := Complex.ofRealCLM.hasFDerivAt.comp z hg.hasFDerivAt
  refine hasFDerivAt_of_restrictScalars ℝ (df.sub (dg.const_mul (2 * I))) ?_
  ext v : 1
  change (fderiv ℝ f z v : ℂ) - I * (fderiv ℝ f z (I • v) : ℂ) =
    (fderiv ℝ f z v : ℂ) - 2 * I * (fderiv ℝ g z v : ℂ)
  rw [← conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- Holomorphicity of the jump in the order used for Dolbeault primitives.
The pullback identity is written directly on real tangent vectors. -/
theorem primitive_jump {φ : E → F} {f' g' : F → ℝ}
    (dφ : DifferentiableAt ℂ φ z)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (hf' : DifferentiableAt ℝ f' (φ z)) (hg' : DifferentiableAt ℝ g' (φ z))
    (pull : ∀ v, fderiv ℝ g z v - fderiv ℝ f z (I • v) / 2 =
      fderiv ℝ g' (φ z) (fderiv ℝ φ z v) -
        fderiv ℝ f' (φ z) (I • fderiv ℝ φ z v) / 2) :
    DifferentiableAt ℂ ((fun w => (f w : ℂ) - 2 * I * (g w : ℂ)) -
      (fun w => (f' w : ℂ) - 2 * I * (g' w : ℂ)) ∘ φ) z := by
  have dr := dφ.restrictScalars ℝ
  have cr (v : E) : fderiv ℝ φ z (I • v) = I • fderiv ℝ φ z v := by
    rw [dφ.fderiv_restrictScalars ℝ]
    exact map_smul (fderiv ℂ φ z) I v
  have conjugate (v : E) :
      2 * fderiv ℝ (g - g' ∘ φ) z v = fderiv ℝ (f - f' ∘ φ) z (I • v) := by
    rw [fderiv_sub hg (hg'.comp z dr), fderiv_sub hf (hf'.comp z dr),
      fderiv_comp z hg' dr, fderiv_comp z hf' dr]
    change 2 * (fderiv ℝ g z v - fderiv ℝ g' (φ z) (fderiv ℝ φ z v)) =
      fderiv ℝ f z (I • v) - fderiv ℝ f' (φ z) (fderiv ℝ φ z (I • v))
    rw [cr]
    linear_combination 2 * pull v
  have jump := primitive_derivative (hf.sub (hf'.comp z dr)) (hg.sub (hg'.comp z dr)) conjugate
  apply jump.differentiableAt.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun w => by
    simp only [Pi.sub_apply, Function.comp_apply, Complex.ofReal_sub]
    ring

end Kahler.ComplexCoordinates
