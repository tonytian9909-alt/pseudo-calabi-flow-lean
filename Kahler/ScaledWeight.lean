module

public import Kahler.WeightedDecay
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Dyadic weights normalized at a pole

Subtracting the potential at q keeps the unnormalized density equal
to one there. Halving both the exponent and the metric scale then
takes an exact square root, including at zeros of the test function.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory

variable {X : Type*} {φ : X → ℝ} {q : X} {j : ℕ} {b : ℝ} {h : X → ℂ}

def scaledWeight (φ : X → ℝ) (q : X) (j : ℕ) (b : ℝ) (h : X → ℂ) :=
  peakWeight h (fun x => 2 ^ j * (φ x - φ q)) (b / 2) 0

theorem scaledWeight_apply (φ : X → ℝ) (q : X) (j : ℕ) (b : ℝ) (h : X → ℂ) (x : X) :
    scaledWeight φ q j b h x = ‖h x‖ ^ b * Real.exp (-(2 ^ j * (φ x - φ q))) := by
  rw [scaledWeight, peakWeight, add_zero, ← Real.rpow_natCast_mul (norm_nonneg _)]
  norm_num [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]

theorem scaledWeight_pole (hh : h q = 1) : scaledWeight φ q j b h q = 1 := by
  simp [scaledWeight_apply, hh]

theorem scaledWeight_nonneg (φ : X → ℝ) (q : X) (j : ℕ) (b : ℝ) (h : X → ℂ) (x : X) :
    0 ≤ scaledWeight φ q j b h x := by
  rw [scaledWeight_apply]
  exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le

theorem scaledWeight_zero (φ : X → ℝ) (q : X) (b : ℝ) (h : X → ℂ) (x : X) :
    scaledWeight φ q 0 b h x = peakWeight h φ (b / 2) 0 x * Real.exp (φ q) := by
  rw [scaledWeight, peakWeight, peakWeight, pow_zero, one_mul, mul_assoc, ← Real.exp_add,
    neg_sub, sub_eq_neg_add]

/-- A fourth power at exponent 1/2 realizes the ordinary weighted L² test. -/
theorem scaledWeight_fourth (φ : X → ℝ) (q : X) (j : ℕ) (h : X → ℂ) :
    scaledWeight φ q j (1/2) (fun x => h x ^ 4) =
      fun x => ‖h x‖ ^ 2 * Real.exp (-(2 ^ j * (φ x - φ q))) := by
  funext x
  rw [scaledWeight_apply, norm_pow, ← Real.rpow_natCast_mul (norm_nonneg _)]
  norm_num

theorem scaledWeight_sqrt (φ : X → ℝ) (q : X) (j : ℕ) (b : ℝ) (h : X → ℂ) (x : X) :
    Real.sqrt (scaledWeight φ q (j+1) b h x) = scaledWeight φ q j (b/2) h x := by
  rw [scaledWeight_apply, scaledWeight_apply,
    Real.sqrt_mul (Real.rpow_nonneg (norm_nonneg _) _), ← Real.exp_half,
    Real.sqrt_eq_rpow, ← Real.rpow_mul (norm_nonneg _), pow_succ]
  ring_nf

theorem scaledWeight_half [MeasurableSpace X] {μ : Measure X} {I : ℝ} (hi : 0 < I)
    (rt : Integrable (fun x => Real.sqrt (scaledWeight φ q (j+1) b h x / I)) μ) :
    Integrable (scaledWeight φ q j (b/2) h) μ ∧
      (∫ x, scaledWeight φ q j (b/2) h x ∂μ) ^ 2 =
        I * (∫ x, Real.sqrt (scaledWeight φ q (j+1) b h x / I) ∂μ) ^ 2 := by
  have eq : scaledWeight φ q j (b/2) h =
      fun x => Real.sqrt I * Real.sqrt (scaledWeight φ q (j+1) b h x / I) := by
    funext x
    rw [Real.sqrt_div (scaledWeight_nonneg _ _ _ _ _ _), scaledWeight_sqrt,
      mul_div_cancel₀ _ (Real.sqrt_pos.mpr hi).ne']
  rw [eq, integral_const_mul, mul_pow, Real.sq_sqrt hi.le]
  exact ⟨rt.const_mul _, rfl⟩

end Kahler
