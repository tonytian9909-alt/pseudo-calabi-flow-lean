module

public import Kahler.LinearizedDuality

/-! # Bounded symmetric operators from weak test identities

A dense family of tests determines a weak solution uniquely, even for a
single right-hand side. Symmetry on tests identifies the action on the
range and makes the adjoint solve the same weak equation.
-/
@[expose] public section
namespace Kahler
open ContinuousLinearMap
open scoped RealInnerProductSpace InnerProduct

variable {Z H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem weak_solution_unique {D : Z → H} (dense : DenseRange D) {u v : H} {g : Z → ℝ}
    (hu : ∀ z, ⟪D z, u⟫ = g z) (hv : ∀ z, ⟪D z, v⟫ = g z) : u = v :=
  dense.eq_of_inner_right ℝ fun z => (hu z).trans (hv z).symm

/-- The weak identity alone determines the operator. The test space
needs no topology, and the test map need not be injective. -/
theorem symmetric_inverse [AddCommGroup Z] [Module ℝ Z] [CompleteSpace H]
    (D A : Z →ₗ[ℝ] H) {C : ℝ} (hc : 0 ≤ C) (bound : ∀ z, ‖A z‖ ≤ C * ‖D z‖)
    (symm : ∀ x y, ⟪D x, A y⟫ = ⟪A x, D y⟫) (dense : DenseRange D) :
    ∃ R : H →L[ℝ] H, ‖R‖ ≤ C ∧ (∀ w z, ⟪D z, R w⟫ = ⟪A z, w⟫) ∧
      (∀ z, R (D z) = A z) ∧ IsSelfAdjoint R ∧
      ∀ S : H →L[ℝ] H, (∀ w z, ⟪D z, S w⟫ = ⟪A z, w⟫) → S = R := by
  obtain ⟨R, norm, weak, _⟩ := weak_adjoint D A hc bound
  have act (y) : R (D y) = A y :=
    weak_solution_unique dense (weak (D y)) (fun x => symm x y)
  have unique (S : H →L[ℝ] H) (eq : ∀ w z, ⟪D z, S w⟫ = ⟪A z, w⟫) : S = R :=
    ContinuousLinearMap.ext fun w => weak_solution_unique dense (eq w) (weak w)
  refine ⟨R, norm, weak, act, isSelfAdjoint_iff'.mpr (unique (R†) ?_), unique⟩
  intro w z
  rw [adjoint_inner_right, act]

/-- The contractive case of `symmetric_inverse`, used for resolvents. -/
theorem symmetric_resolvent [AddCommGroup Z] [Module ℝ Z] [CompleteSpace H]
    (D A : Z →ₗ[ℝ] H) (bound : ∀ z, ‖A z‖ ≤ ‖D z‖)
    (symm : ∀ x y, ⟪D x, A y⟫ = ⟪A x, D y⟫) (dense : DenseRange D) :
    ∃ R : H →L[ℝ] H, ‖R‖ ≤ 1 ∧ (∀ w z, ⟪D z, R w⟫ = ⟪A z, w⟫) ∧
      (∀ z, R (D z) = A z) ∧ IsSelfAdjoint R ∧
      ∀ S : H →L[ℝ] H, (∀ w z, ⟪D z, S w⟫ = ⟪A z, w⟫) → S = R :=
  symmetric_inverse D A zero_le_one (by simpa only [one_mul] using bound) symm dense

end Kahler
