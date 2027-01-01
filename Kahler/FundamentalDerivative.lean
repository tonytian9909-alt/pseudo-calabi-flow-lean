module

public import Kahler.FundamentalForm
public import Kahler.ExteriorTwo
public import Kahler.ExteriorSymmetry
import Kahler.MatrixInverse
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! # Exterior differentiation of the fundamental form

The Hermitian constraint needs to hold locally, while the derivative
is taken in the full matrix space. On fixed vectors the derivative
agrees with the variation of the coordinate pairing.
-/
@[expose] public section
namespace Kahler.ComplexCoordinates
open Filter MatrixCalculus
open scoped Topology Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι]
local notation "W" => (ι → ℂ)

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : E → Matrix ι ι ℂ} {z : E}

theorem hermitian_fderiv (reg : DifferentiableAt ℝ T z)
    (herm : ∀ᶠ y in 𝓝 z, (T y).IsHermitian) (u : E) :
    (fderiv ℝ T z u).IsHermitian := by
  let L : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ := LinearMap.toContinuousLinearMap {
    toFun := Matrix.conjTranspose
    map_add' := Matrix.conjTranspose_add
    map_smul' := by intro t A; rw [Matrix.conjTranspose_smul,star_trivial]; rfl }
  have eq : (L ∘ T) =ᶠ[𝓝 z] T := herm.mono fun _ h => h.eq
  exact DFunLike.congr_fun ((L.hasFDerivAt.comp z reg.hasFDerivAt).fderiv.symm.trans eq.fderiv_eq) u

theorem fderiv_fundamental_apply (reg : DifferentiableAt ℝ T z) (u : E) (v w : W) :
    fderiv ℝ (fun y => fundamental (T y) ![v,w]) z u =
      fundamental (fderiv ℝ T z u) ![v,w] := by
  have d := fundamentalCLM.hasFDerivAt.comp z reg.hasFDerivAt
  exact (fderiv_continuousAlternatingMap_apply_const_apply d.differentiableAt ![v,w] u).trans
    (congrArg (fun A => A ![v,w]) (DFunLike.congr_fun d.fderiv u))

end

variable {T : (ι → ℂ) → Matrix ι ι ℂ} {z : ι → ℂ}

theorem variation_eq_fderiv (reg : DifferentiableAt ℝ T z)
    (herm : ∀ᶠ y in 𝓝 z, (T y).IsHermitian) (u v w : W) :
    variation T z u v w = fderiv ℝ (fun y => fundamental (T y) ![v,w]) z u := by
  rw [fderiv_fundamental_apply reg,fundamental_apply (hermitian_fderiv reg herm u)]
  simp only [variation,entry_fderiv reg]

theorem extDeriv_fundamental_eq_zero_iff (reg : DifferentiableAt ℝ T z)
    (herm : ∀ᶠ y in 𝓝 z, (T y).IsHermitian) :
    extDeriv (fundamental ∘ T) z = 0 ↔
      ∀ u v w, variation T z u v w - variation T z v u w + variation T z w u v = 0 := by
  have d : DifferentiableAt ℝ (fundamental ∘ T) z := fundamentalCLM.differentiableAt.comp z reg
  simp only [extDeriv_two_eq_zero_iff d,Function.comp_apply,variation_eq_fderiv reg herm]

end Kahler.ComplexCoordinates
