module

public import Kahler.ClosedForm

/-! # Checking positivity on a subcover

Use the invertible transition Jacobian at each point. Neither the full
atlas nor the subcover has to be finite, and the subcover may repeat
charts. Closedness from local potentials is supplied by `ClosedForm`.
-/
@[expose] public section
namespace Kahler.ComplexCover.Form
open Matrix ComplexCoordinates
open scoped ComplexOrder

variable {ι κ J X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X}

theorem positive_of_cover (H : a.Form) (j : J → κ)
    (covers : ∀ x, ∃ i, x ∈ (a.e (j i)).target)
    (pos : ∀ i y, y ∈ (a.e (j i)).source → (H.coeff (j i) y).PosDef) :
    ∀ k y, y ∈ (a.e k).source → (H.coeff k y).PosDef := by
  intro k y hy
  obtain ⟨i, hi⟩ := covers (a.e k y)
  rw [H.change hy hi]
  exact PosDef.mul_mul_conjTranspose_same (pos i _ (a.tr_mem hi))
    (vecMul_injective_of_isUnit ((jac _ _).isUnit_iff_isUnit_det.mpr (a.tr_unit hy hi)))

/-- Given arbitrary local primitives, only the positivity check needs
to be performed on the selected charts. -/
theorem isKahler_iff_of_cover (H : a.Form) (j : J → κ)
    (covers : ∀ x, ∃ i, x ∈ (a.e (j i)).target) :
    H.IsKahler ↔ a.LocalGram H.coeff ∧
      ∀ i y, y ∈ (a.e (j i)).source → (H.coeff (j i) y).PosDef :=
  ⟨fun h => ⟨h.locallyKahler.primitive, fun i => h.positive (j i)⟩,
    fun ⟨prim, pos⟩ => LocallyKahler.isKahler ⟨H.positive_of_cover j covers pos, prim⟩⟩

end Kahler.ComplexCover.Form
