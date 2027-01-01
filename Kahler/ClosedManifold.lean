module

public import Kahler.ClosedForm
public import Kahler.ManifoldKahler

/-! # A Kähler metric on the tangent spaces

The smoothness and closedness tests are on the original complex charts.
Their two-form is the pullback of the imaginary part of the given
Hermitian pairing, with the real metric normalization of this library.
-/
@[expose] public section
noncomputable section
namespace Kahler.HermitianField
open ComplexCoordinates
open scoped ContDiff Manifold Matrix.Norms.Operator

variable {ι M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  [ChartedSpace (ι → ℂ) M] (g : HermitianField ι M)
local notation "W" => (ι → ℂ)

def chartForm (x : M) : W → W [⋀^Fin 2]→L[ℝ] ℝ := fundamental ∘ g.matrix x

theorem chartForm_apply (x : M) (y v w : W) :
    g.chartForm x y ![v,w] = -2 * (g.pair x y v w).im := by
  rw [chartForm,Function.comp_apply,fundamental_apply_dot (g.matrix_hermitian x y) v w,g.pair_eq]

structure IsKahler : Prop where
  smooth : ∀ x, ContDiffOn ℝ ∞ (g.matrix x) (chartAt W x).target
  closed : ∀ x y, y ∈ (chartAt W x).target → extDeriv (g.chartForm x) y = 0

variable [IsManifold 𝓘(ℂ, ι → ℂ) ∞ M] [CompactSpace M] {g}

/-- Selecting the finite cover does not require any new regularity data. -/
theorem IsKahler.toForm (h : g.IsKahler) : g.toForm.IsKahler where
  positive _ _ hy := g.coeff_posDef hy
  smooth i := h.smooth i.val
  closed i := h.closed i.val

theorem IsKahler.localGram (h : g.IsKahler) :
    (ComplexCover.of_manifold ι M).LocalGram g.toForm.coeff :=
  h.toForm.locallyKahler.primitive

end Kahler.HermitianField
