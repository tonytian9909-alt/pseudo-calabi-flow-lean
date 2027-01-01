module

public import Kahler.EnergyTest
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Hilbert completion of a coercive test form

Extend the inclusion by its norm bound. The identity with the test
operator implies that its extension remains injective. This is the
closability step, which does not follow from a contraction bound alone.
-/
@[expose] public section
noncomputable section
namespace Kahler.EnergyCore
open UniformSpace
open scoped RealInnerProductSpace

variable {Z H : Type*} [AddCommGroup Z] [Module ℝ Z]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] (c : EnergyCore Z H)

abbrev Space := Completion c.Test

def ofTest : Z →ₗ[ℝ] c.Space :=
  (Completion.toComplₗᵢ : c.Test →ₗᵢ[ℝ] c.Space).toLinearMap.comp c.test.toLinearMap

theorem denseRange_ofTest : DenseRange c.ofTest :=
  Completion.denseRange_coe.comp c.test.surjective.denseRange (Completion.continuous_coe _)

theorem inner_ofTest (x y : Z) : ⟪c.ofTest x, c.ofTest y⟫ = ⟪c.D x, c.A y⟫ :=
  (Completion.inner_coe (𝕜 := ℝ) (c.test x) (c.test y)).trans (c.test_inner x y)

theorem test_bound (x : Z) : ‖c.A x‖ ≤ 1 * ‖c.ofTest x‖ := by
  change ‖c.A x‖ ≤ 1 * ‖(c.test x : Completion c.Test)‖
  rw [one_mul, Completion.norm_coe]
  exact c.norm_A_le_test x

variable [CompleteSpace H]

def inclusion : c.Space →L[ℝ] H := c.A.extendOfNorm c.ofTest

theorem inclusion_norm : ‖c.inclusion‖ ≤ 1 :=
  LinearMap.opNorm_extendOfNorm_le c.denseRange_ofTest zero_le_one c.test_bound

@[simp] theorem inclusion_ofTest (x : Z) : c.inclusion (c.ofTest x) = c.A x :=
  LinearMap.extendOfNorm_eq c.denseRange_ofTest ⟨1, c.test_bound⟩ x

theorem pairing_ofTest (x : Z) (v : c.Space) :
    ⟪c.ofTest x, v⟫ = ⟪c.D x, c.inclusion v⟫ := by
  refine isClosed_property c.denseRange_ofTest
    (isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner c.inclusion.continuous)) ?_ v
  intro y
  rw [id_eq, c.inner_ofTest, c.inclusion_ofTest]

theorem inclusion_injective : Function.Injective c.inclusion := by
  intro v u eq
  apply c.denseRange_ofTest.eq_of_inner_right ℝ
  intro x
  rw [c.pairing_ofTest, c.pairing_ofTest, eq]

end Kahler.EnergyCore
