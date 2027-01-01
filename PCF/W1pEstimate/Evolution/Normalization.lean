module

public import Kahler.Modulus
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith

/-! # The additive constant of the potential in time-dependent tests

The point of normalization stays fixed in space. A time-dependent
additive term in the original velocity cancels. The shifted source is
only used in the test equation, without changing the normalization of
the pressure in the flow model.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Potential
open Kahler

variable {X : Type*} {A B D t c : ℝ} {φ : ℝ → X → ℝ} {P F : X → ℝ}

/-- Use this source with φ(t,x) − φ(t,o) in the weighted tests. -/
def centeredSource (o : X) (P F : X → ℝ) (x : X) := P x - (P o + F o)

theorem centered_velocity (o : X)
    (flow : ∀ x, HasDerivAt (fun s => φ s x) (F x + P x + c) t) (x : X) :
    HasDerivAt (fun s => φ s x - φ s o) (F x + centeredSource o P F x) t := by
  have h := (flow x).sub (flow o)
  rw [show F x + centeredSource o P F x = (F x + P x + c) - (F o + P o + c) by
    unfold centeredSource; linarith]
  exact h

/-- Oscillation of φ replaces an absolute bound. The only extra term
in the source is the value of F at the base point. -/
theorem centered_bounds (o : X) (ha : ∀ x y, |φ t x - φ t y| ≤ A)
    (hd : ∀ x y, |P x - P y| ≤ D) (hb : ∀ x, |F x| ≤ B) (x : X) :
    |φ t x - φ t o| ≤ A ∧ |centeredSource o P F x| ≤ D+B := by
  refine ⟨ha x o, ?_⟩
  rw [centeredSource, ← sub_sub]
  exact (abs_sub _ _).trans (add_le_add (hd x o) (hb o))

theorem centered_near [PseudoMetricSpace X] {w : ℝ → ℝ} {δ : ℝ}
    (o : X) (F : X → ℝ) (h : Near w δ P) : Near w δ (centeredSource o P F) :=
  h.sub_const (P o + F o)

end PCF.ContinuationEstimates.Potential
