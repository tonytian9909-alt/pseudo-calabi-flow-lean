module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Poincaré tests with a local slope bound

The auxiliary distances can differ from the ambient metric. Only the
ambient topology, pointwise distance and triangle inequality enter the
estimate for exponentials. Differentiability of distance is unnecessary.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {d : X → X → ℝ} {f : X → ℝ}

/-- A bound for the local Lipschitz constant with one endpoint fixed. -/
def SlopeBound (d : X → X → ℝ) (z g : X → ℝ) : Prop :=
  ∀ x, ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝 x, |z y - z x| ≤ (g x + ε) * d x y

/-- The real-gradient convention is built into the coefficient. For
a complex Poincaré constant P the corresponding coefficient is P/2. -/
def SlopePoincare [MeasurableSpace X] (μ : Measure X) (d : X → X → ℝ) (P : ℝ) : Prop :=
  ∀ z g : X → ℝ, Continuous z → Continuous g → (∀ x, 0 ≤ g x) → SlopeBound d z g →
    (∫ x, z x ^ 2 ∂μ) - (∫ x, z x ∂μ)^2 ≤ P * ∫ x, g x ^ 2 ∂μ

private theorem exp_sub (x y : ℝ) :
    Real.exp x - Real.exp y ≤ Real.exp x * |x-y| := by
  have h := Real.add_one_le_exp (y-x)
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at h
  linarith only [h,mul_le_mul_of_nonneg_left (le_abs_self (x-y)) (Real.exp_pos x).le]

theorem slope_exp (hf : Continuous f) (lip : ∀ x y, |f y - f x| ≤ d x y) (t : ℝ) :
    SlopeBound d (fun x => Real.exp (t*f x)) (fun x => |t| * Real.exp (t*f x)) := by
  intro x ε he
  have cont : Continuous (fun y => |t| * Real.exp (t*f y)) :=
    continuous_const.mul (continuous_const.mul hf).rexp
  filter_upwards [cont.continuousAt.eventually (gt_mem_nhds
    (lt_add_of_pos_right (|t| * Real.exp (t*f x)) he))] with y hy
  have nn := (abs_nonneg _).trans (lip x y)
  have bound (u : ℝ) (hu : |t| * Real.exp u ≤ |t| * Real.exp (t*f x) + ε) :
      Real.exp u * |t*f y - t*f x| ≤ (|t| * Real.exp (t*f x) + ε) * d x y := by
    rw [← mul_sub,abs_mul,← mul_assoc,mul_comm (Real.exp u)]
    exact mul_le_mul hu (lip x y) (abs_nonneg _) (by positivity)
  apply abs_sub_le_iff.mpr
  refine ⟨(exp_sub _ _).trans (bound _ (le_of_lt hy)),?_⟩
  have rev := exp_sub (t*f x) (t*f y)
  rw [abs_sub_comm] at rev
  exact rev.trans (bound _ (le_add_of_nonneg_right he.le))

end Kahler
