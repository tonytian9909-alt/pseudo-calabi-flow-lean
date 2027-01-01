module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform ball comparison from dyadic heat gains

This is the last step of Tian–Zheng, Lemma 5.1. Index zero here
corresponds to E₁ in Definition 5.7. Thus the first cost is at 2s
and the last cost in N steps is at 2^N s.
-/
@[expose] public section
namespace PCF.LCMA

variable {X : Type*}

/-- The consequence of the heat estimates when comparison fails.
Only the increments up to the last admissible scale are used. -/
def HeatGain (dist : ℝ → X → X → ℝ) (A R T g C : ℝ) : Prop :=
  ∀ t, 0 < t → t ≤ T → ∀ s, 0 < s → s ≤ t → ∀ x y, dist s x y < R → A ≤ dist t x y →
    ∃ E : ℕ → ℝ, (∀ j, 0 ≤ E j ∧ E j ≤ 2) ∧
      ∀ j : ℕ, (2 : ℝ) ^ (j + 1) * s ≤ t →
        E j + g - C * (2 ^ (j + 1) * s / t) ≤ E (j + 1)

/-- Summing (5.6) loses at most twice the coefficient of the last
scale. For g = c_R and C = 4 C₁ / A this gives N c_R ≤ 2 + 8 C₁ / A. -/
theorem dyadic_gain_bound {g C s t : ℝ} (hc : 0 ≤ C) (hs : 0 < s) (ht : 0 < t)
    {E : ℕ → ℝ} (bound : ∀ j, 0 ≤ E j ∧ E j ≤ 2)
    (step : ∀ j : ℕ, (2 : ℝ) ^ (j + 1) * s ≤ t →
      E j + g - C * (2 ^ (j + 1) * s / t) ≤ E (j + 1))
    (N : ℕ) (fits : (2 : ℝ) ^ N * s ≤ t) : N * g ≤ 2 + 2 * C := by
  have acc : (N : ℝ) * g ≤ E N + 2 * C * (2 ^ N * s / t) := by
    induction N with
    | zero =>
      rw [Nat.cast_zero, zero_mul]
      exact add_nonneg (bound 0).1 (by positivity)
    | succ n ih =>
      have prev : (2 : ℝ) ^ n * s ≤ t := le_trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)) hs.le) fits
      have inc := step n fits
      rw [Nat.cast_succ, add_mul, one_mul, pow_succ', mul_assoc 2 ((2 : ℝ) ^ n),
        mul_div_assoc]
      rw [pow_succ', mul_assoc 2 ((2 : ℝ) ^ n), mul_div_assoc] at inc
      linarith only [ih prev, inc]
  exact acc.trans (add_le_add (bound N).2
    (mul_le_of_le_one_right (by positivity) ((div_le_one ht).mpr fits)))

/-- The scale ratio is chosen from the gain and loss alone, before
the distance family, the radii, the time threshold and the points. -/
theorem comparison {g C : ℝ} (hg : 0 < g) (hc : 0 ≤ C) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧
      ∀ (dist : ℝ → X → X → ℝ) (A R T : ℝ), HeatGain dist A R T g C →
        ∀ t, 0 < t → t ≤ T → ∀ s, 0 < s → s ≤ a * t →
          ∀ x y, dist s x y < R → dist t x y < A := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((2 + 2 * C) / g)
  have hn : 0 < N := Nat.cast_pos.mp ((by positivity : 0 < (2 + 2 * C) / g).trans hN)
  have ha := inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) hn.ne')
  refine ⟨((2 : ℝ) ^ N)⁻¹, by positivity, ha, ?_⟩
  intro dist A R T gain t ht htT s hs hst x y close
  by_contra! far
  have le := hst.trans (mul_le_of_le_one_left ht.le ha.le)
  obtain ⟨E,bound,step⟩ := gain t ht htT s hs le x y close far
  exact ((div_lt_iff₀ hg).mp hN).not_ge
    (dyadic_gain_bound hc hs ht bound step N ((le_inv_mul_iff₀ (by positivity)).mp hst))

end PCF.LCMA
