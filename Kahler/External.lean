module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Cited spatial estimates, in the forms used by the applications

These predicates have no default instance. H ranges over normalized
admissible potentials for one background. The geometric interpretation
of each observable is an obligation of the caller.
-/
@[expose] public section
namespace Kahler.External

variable {H X : Type*}

/-- Chen–He §4, in the form of Cheng–Tian Thm 4.2. The chosen
Hölder exponent must be one supplied by the estimate. -/
def ChenHe (n : ℕ) (q α : ℝ) (background potential : ℝ → H → ℝ) : Prop :=
  2 * (n : ℝ) < q → ∀ C : ℝ, ∃ A : ℝ, ∀ h,
    background q h ≤ C → potential α h ≤ A

/-- Distance part of Tian–Zheng (6.11), citing Darvas. d is distance
to the fixed origin. Both constants are uniform over H. -/
def Darvas (J d : H → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ h, J h / C - C ≤ d h ∧ d h ≤ C * J h + C

theorem Darvas.boundJ {J d : H → ℝ} (a : Darvas J d) (D : ℝ) :
    ∃ R : ℝ, ∀ h, d h ≤ D → J h ≤ R := by
  obtain ⟨C, hc, h⟩ := a
  exact ⟨(D+C)*C, fun x hx => (div_le_iff₀ hc).mp (by linarith only [(h x).1, hx])⟩

theorem Darvas.boundDist {J d : H → ℝ} (a : Darvas J d) (R : ℝ) :
    ∃ D : ℝ, ∀ h, J h ≤ R → d h ≤ D := by
  obtain ⟨C, hc, h⟩ := a
  exact ⟨C*R+C, fun x hx => (h x).2.trans (add_le_add (mul_le_mul_of_nonneg_left hx hc.le)
    le_rfl)⟩

/-- Upper bound for subsolutions in one *fixed* background. The relation
solves must specify the admissible regularity of the representative. -/
def GreenUpper (mean : (X → ℝ) → ℝ) (solves : (X → ℝ) → (X → ℝ) → Prop) : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∃ L : ℝ, ∀ u f, solves u f → (∀ x, -B ≤ f x) →
    ∀ x, u x ≤ mean u + L

end Kahler.External
