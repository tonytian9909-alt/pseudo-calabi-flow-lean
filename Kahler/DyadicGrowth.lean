module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Relative volume bounds for a fixed metric at dyadic metric scales -/
@[expose] public section
noncomputable section
namespace Kahler

open MeasureTheory

variable {X : Type*} [MeasurableSpace X]

def dyadicDistance (d : X → X → ℝ) (j : ℕ) (q x : X) :=
  Real.sqrt 2 ^ j * d q x

def dyadicVolume (μ : Measure X) (d : X → X → ℝ) (j : ℕ) (q : X) :=
  μ.real {x | dyadicDistance d j q x < 1}

structure DyadicGrowth (μ : Measure X) (d : X → X → ℝ) (A C : ℝ) : Prop where
  positive : ∀ j q, 0 < dyadicVolume μ d j q
  growth : ∀ j q (R : ℝ), 1 ≤ R → μ.real {x | dyadicDistance d j q x < R} ≤
    C * Real.exp (A * R) * dyadicVolume μ d j q
  centers : ∀ q y, dyadicVolume μ d 0 q ≤
    C * Real.exp (A * d q y) * dyadicVolume μ d 0 y

variable {d : X → X → ℝ} {μ : Measure X} {A C : ℝ}

omit [MeasurableSpace X] in
@[simp] theorem dyadicDistance_zero (d : X → X → ℝ) (x y : X) :
    dyadicDistance d 0 x y = d x y := by simp [dyadicDistance]

omit [MeasurableSpace X] in
theorem dyadicDistance_succ (d : X → X → ℝ) (j : ℕ) (q x : X) :
    dyadicDistance d (j+1) q x = Real.sqrt 2 * dyadicDistance d j q x := by
  rw [dyadicDistance, pow_succ', mul_assoc, dyadicDistance]

theorem dyadicVolume_succ (μ : Measure X) [IsFiniteMeasure μ]
    (d : X → X → ℝ) (j : ℕ) (q : X) :
    dyadicVolume μ d (j+1) q ≤ dyadicVolume μ d j q := by
  refine measureReal_mono (fun x hx => ?_)
  change dyadicDistance d (j+1) q x < 1 at hx
  rw [dyadicDistance_succ] at hx
  exact lt_of_not_ge fun h => hx.not_ge (one_le_mul_of_one_le_of_one_le
    (Real.one_le_sqrt.mpr (by norm_num)) h)

/-- Iterated doubling suffices for (3.45). The coefficient of j need
not be sharp, since the backward iteration absorbs every linear loss. -/
theorem DyadicGrowth.log_floor (g : DyadicGrowth μ d A C) (hc : 0 < C) (j : ℕ) (q : X) :
    Real.log (dyadicVolume μ d 0 q) ≤ Real.log (dyadicVolume μ d j q) +
      j * (Real.log C + A * Real.sqrt 2) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have small := g.growth (j+1) q (Real.sqrt 2) (Real.one_le_sqrt.mpr (by norm_num))
    have eq : {x | dyadicDistance d (j+1) q x < Real.sqrt 2} =
        {x | dyadicDistance d j q x < 1} := by
      ext x
      simp only [Set.mem_ofPred_eq,dyadicDistance_succ]
      simpa only [mul_one] using
        (mul_lt_mul_iff_right₀ (by positivity : 0 < Real.sqrt 2) :
          Real.sqrt 2 * dyadicDistance d j q x < Real.sqrt 2 * 1 ↔ _)
    rw [eq] at small
    have l := Real.log_le_log (g.positive j q) small
    rw [Real.log_mul (by positivity) (g.positive _ _).ne',
      Real.log_mul hc.ne' (Real.exp_pos _).ne',Real.log_exp] at l
    push_cast
    linarith only [l,ih]

end Kahler
