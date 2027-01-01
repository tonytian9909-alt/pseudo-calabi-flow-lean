module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Averaging the same scales in two families of functions

In the two columns the weights must agree. The interval controls
which comparisons can be made after taking a convex combination.
-/
@[expose] public section
namespace PCF.LCMA.Averaging

variable {X : Type*}

inductive Block (f u : ℝ → X → ℝ) (l r : ℝ) : (X → ℝ) → (X → ℝ) → Prop
  | single {t : ℝ} (lo : l ≤ t) (hi : t ≤ r) : Block f u l r (f t) (u t)
  | mix {F U G V : X → ℝ} (h : Block f u l r F U) (k : Block f u l r G V)
      {p s : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s) (sum : p + s = 1) :
      Block f u l r (fun x => p * F x + s * G x) (fun x => p * U x + s * V x)

/-- Transferring the second column to any sufficiently small scale
reduces the upper bound for the sum by κ. Here q is the inverse of Q. -/
def Drop (f u : ℝ → X → ℝ) (q κ : ℝ) : Prop :=
  ∀ {l r : ℝ}, 0 < l → r ≤ 1 → ∀ {F U}, Block f u l r F U →
    ∀ {D : ℝ}, (∀ x, F x + U x ≤ D) →
      ∀ {v : ℝ}, 0 < v → v ≤ q * l → ∀ x, F x + u v x ≤ D - κ

end PCF.LCMA.Averaging
