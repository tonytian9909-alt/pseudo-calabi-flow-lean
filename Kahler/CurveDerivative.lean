module

public import Mathlib.Geometry.Manifold.Instances.Icc

/-! # Coordinate velocity of a curve in a real manifold -/
@[expose] public section
namespace Kahler
open scoped Manifold

/-- In the preferred chart at the point, the tangent velocity evaluated
on the unit time vector is the ordinary derivative of the coordinate curve.
The same time set is used on both sides, including at endpoints. -/
theorem curve_derivative {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {γ : ℝ → M} {s : Set ℝ} {t : ℝ}
    (h : MDifferentiableWithinAt 𝓘(ℝ) 𝓘(ℝ,E) γ s t) :
    tangentSpaceCastModel 𝓘(ℝ,E) (γ t) (mfderivWithin 𝓘(ℝ) 𝓘(ℝ,E) γ s t 1) =
      derivWithin (chartAt E (γ t) ∘ γ) s t := by
  rw [h.mfderivWithin, modelWithCornersSelf_coe, Set.range_id, Set.inter_univ]
  rfl

end Kahler
