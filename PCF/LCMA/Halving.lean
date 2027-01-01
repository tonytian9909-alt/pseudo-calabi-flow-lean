module

public import PCF.LCMA.Oscillation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # From uniform halving on smaller scales to a power bound -/
@[expose] public section
namespace PCF.LCMA.Averaging

/-- The exponent is chosen from the scale ratio alone. Induction keeps
the estimate at every smaller scale, so A need not be monotone in t. -/
theorem power {X : Type*} {a : ℝ} (ha : 0 < a) (ha₁ : a < 1) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ (A : ℝ → X → ℝ) (C : ℝ), 0 < C →
      (∀ t, 0 < t → t ≤ 1 → ∀ x, A t x ≤ C) →
      (∀ r : ℝ, 0 < r → r ≤ 1 → ∀ D : ℝ, 0 < D →
        (∀ t, 0 < t → t ≤ r → ∀ x, A t x ≤ D) →
        ∀ v, 0 < v → v ≤ a * r → ∀ x, A v x ≤ D / 2) →
      ∀ t, 0 < t → t ≤ 1 → ∀ x, A t x ≤ (2 * C) * t ^ η := by
  obtain ⟨η,hη,hη₁,gap⟩ := exists_oscillation_exponent ha
    (by norm_num : (1 : ℝ) / 2 < 1) (κ := 1) zero_lt_one
  refine ⟨η, hη, (lt_min_iff.mp hη₁).1, ?_⟩
  intro A C hC bound half t ht ht₁
  obtain ⟨n,R,lo,hi,rfl⟩ := geometric_scale ha ha₁ ht ht₁
  rw [mul_one] at lo
  have hR := ha.trans lo
  suffices h : ∀ v, 0 < v → v ≤ a ^ n * R → ∀ x, A v x ≤ (2 * C) * (a ^ n * R) ^ η from
    h _ ht le_rfl
  clear ht ht₁
  induction n with
  | zero =>
    rw [pow_zero, one_mul]
    intro v hv hle x
    have step := gap.le.trans (Real.rpow_le_rpow ha.le lo.le hη.le)
    apply (bound v hv (hle.trans hi) x).trans
    linarith only [mul_le_mul_of_nonneg_left step hC.le]
  | succ n ih =>
    let r := a ^ n * R
    have hr : 0 < r := mul_pos (pow_pos ha n) hR
    have hr₁ : r ≤ 1 :=
      (mul_le_of_le_one_left hR.le (pow_le_one₀ ha.le ha₁.le)).trans hi
    rw [pow_succ', mul_assoc]
    intro v hv hle x
    refine (half r hr hr₁ (2 * C * r ^ η) (by positivity) ih v hv hle x).trans ?_
    rw [Real.mul_rpow ha.le hr.le]
    linarith only [mul_le_mul_of_nonneg_left gap.le (show 0 ≤ C * r ^ η by positivity)]

end PCF.LCMA.Averaging
