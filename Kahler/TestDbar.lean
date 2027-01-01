module

public import Kahler.WeakDbar
public import Mathlib.Analysis.Distribution.TestFunction

/-! # Complex test functions and the transpose of a single ∂̄ derivative

The pairing in HasWeakDbar is bilinear. The transpose on compactly
supported tests is therefore minus the same derivative, without a
conjugation. No boundary condition on the eventual solution is involved.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory TopologicalSpace ComplexCoordinates ComplexHessian
open scoped Distributions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Ω : Opens (ι → ℂ)}

/-- The operator on complex-valued tests is complex linear even though
both directional derivatives are taken over the reals. -/
def testDbar (j : ι) : 𝓓(Ω, ℂ) →ₗ[ℂ] 𝓓(Ω, ℂ) :=
  (2 : ℂ)⁻¹ • ((TestFunction.lineDerivCLM ℂ (X j) : 𝓓(Ω, ℂ) →L[ℂ] 𝓓(Ω, ℂ)).toLinearMap +
    Complex.I • (TestFunction.lineDerivCLM ℂ (Y j) : 𝓓(Ω, ℂ) →L[ℂ] 𝓓(Ω, ℂ)).toLinearMap)

theorem testDbar_apply (j : ι) (ψ : 𝓓(Ω, ℂ)) (x : ι → ℂ) :
    testDbar j ψ x = dbar (X j) (Y j) ψ x := by
  have line (v : ι → ℂ) : (TestFunction.lineDerivCLM ℂ v ψ : 𝓓(Ω, ℂ)) x =
      fderiv ℝ ψ x v := by
    rw [TestFunction.lineDerivCLM_eq_fderivCLM, TestFunction.fderivCLM_apply, ite_eq_left le_top]
  change (2 : ℂ)⁻¹ * ((TestFunction.lineDerivCLM ℂ (X j) ψ : 𝓓(Ω, ℂ)) x +
    Complex.I * (TestFunction.lineDerivCLM ℂ (Y j) ψ : 𝓓(Ω, ℂ)) x) = _
  rw [line, line, dbar, div_eq_inv_mul]

end Kahler
