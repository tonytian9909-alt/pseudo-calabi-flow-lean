module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-! # A test space with its own energy norm

Two maps into a real inner product space determine a symmetric form.
The lower bound controls the first map and makes the form definite.
The test space keeps this norm separate from any topology on the data.
-/
@[expose] public section
noncomputable section
namespace Kahler
open scoped RealInnerProductSpace

/-- A test embedding A and an operator D paired against it. -/
structure EnergyCore (Z H : Type*) [AddCommGroup Z] [Module ℝ Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  A : Z →ₗ[ℝ] H
  D : Z →ₗ[ℝ] H
  injective : Function.Injective A
  symm : ∀ x y, ⟪D x, A y⟫ = ⟪A x, D y⟫
  lower : ∀ x, ‖A x‖ ^ 2 ≤ ⟪D x, A x⟫

namespace EnergyCore
variable {Z H : Type*} [AddCommGroup Z] [Module ℝ Z]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] (c : EnergyCore Z H)

/-- A distinct copy of the test vectors for each choice of energy. -/
def Test (_ : EnergyCore Z H) := Z

instance : AddCommGroup c.Test := inferInstanceAs (AddCommGroup Z)
instance : Module ℝ c.Test := inferInstanceAs (Module ℝ Z)

def test : Z ≃ₗ[ℝ] c.Test := LinearEquiv.refl ℝ Z

/-- Pair test vectors after returning to the common algebraic domain. -/
@[instance_reducible] def testCore : InnerProductSpace.Core ℝ c.Test where
  inner x y := ⟪c.D (c.test.symm x), c.A (c.test.symm y)⟫
  conj_inner_symm x y := (real_inner_comm _ _).trans (c.symm _ _).symm
  re_inner_nonneg x := (sq_nonneg _).trans (c.lower (c.test.symm x))
  add_left x y z := by rw [map_add, map_add, inner_add_left]
  smul_left x y r := by rw [map_smul, map_smul, real_inner_smul_left]; rfl
  definite x hx := by
    apply c.test.symm.injective
    apply c.injective
    rw [map_zero, map_zero]
    exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero
      (((c.lower (c.test.symm x)).trans_eq hx).antisymm (sq_nonneg _)))

instance : NormedAddCommGroup c.Test :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := c.testCore)

instance : InnerProductSpace ℝ c.Test :=
  InnerProductSpace.ofCore c.testCore.toCore

theorem test_inner (x y : Z) : ⟪c.test x, c.test y⟫ = ⟪c.D x, c.A y⟫ := rfl

theorem test_norm_sq (x : Z) : ‖c.test x‖ ^ 2 = ⟪c.D x, c.A x⟫ :=
  (real_inner_self_eq_norm_sq _).symm.trans (c.test_inner x x)

theorem norm_A_le_test (x : Z) : ‖c.A x‖ ≤ ‖c.test x‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((c.lower x).trans_eq (c.test_norm_sq x).symm)

end EnergyCore
end Kahler
