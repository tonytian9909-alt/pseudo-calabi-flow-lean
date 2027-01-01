module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Power lower bounds for volumes at different time scales

Given comparison between scales within a factor two, halve the larger
time until a single comparison suffices. The volume need not be monotone
as a function of time.
-/
@[expose] public section
namespace Kahler

/-- The doubling constant alone determines the power and prefactor.
The terminal comparison can be between two non-dyadically related times. -/
theorem dyadic_volume {C : ℝ} (hc : 0 < C) :
    ∃ N c : ℝ, 0 < N ∧ 0 < c ∧ ∀ (V : ℝ → ℝ) (T : ℝ),
      (∀ r, 0 < r → r ≤ T → 0 ≤ V r) →
      (∀ r, 0 < r → r ≤ T → ∀ s, 0 < s → s ≤ r → r ≤ 2 * s → V r ≤ C * V s) →
      ∀ r, 0 < r → r ≤ T → ∀ t, 0 < t → t ≤ r → c * (t/r)^N * V r ≤ V t := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (max C 1) one_lt_two
  have pos : 0 < n := Nat.pos_of_ne_zero fun h => by
    rw [h,pow_zero] at hn
    exact hn.not_ge (le_max_right _ _)
  have factor : C ≤ (2 : ℝ)^n := (le_max_left _ _).trans hn.le
  refine ⟨n,C⁻¹, Nat.cast_pos.mpr pos, inv_pos.mpr hc,?_⟩
  intro V T nonneg step r hr hrT t ht htr
  have close (s : ℝ) (hs : 0 < s) (hsT : s ≤ T) (hts : t ≤ s) (le : s ≤ 2*t) :
      (t/s)^n * V s ≤ C * V t := by
    have p := pow_le_one₀ (div_pos ht hs).le ((div_le_one hs).mpr hts) (n := n)
    exact (mul_le_of_le_one_left (nonneg s hs hsT) p).trans (step s hs hsT t ht hts le)
  rw [Real.rpow_natCast, mul_assoc, inv_mul_le_iff₀ hc]
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (r/t) one_lt_two
  have bound := ((div_lt_iff₀ ht).mp hj).le
  clear hj
  induction j generalizing r with
  | zero =>
    rw [pow_zero,one_mul] at bound
    exact close r hr hrT htr (by linarith only [bound,ht])
  | succ j ih =>
    rcases le_or_gt r (2*t) with le|lt
    · exact close r hr hrT htr le
    have half := half_pos hr
    have limit := (half_lt_self hr).le.trans hrT
    have compare := step r hr hrT (r/2) half (half_lt_self hr).le (by linarith)
    rw [pow_succ',mul_assoc] at bound
    calc
      _ ≤ (t/r)^n * (2^n * V (r/2)) := mul_le_mul_of_nonneg_left
        (compare.trans (mul_le_mul_of_nonneg_right factor (nonneg _ half limit)))
        (pow_nonneg (div_pos ht hr).le _)
      _ = (t/(r/2))^n * V (r/2) := by
        rw [← mul_assoc, ← mul_pow, div_div_eq_mul_div, div_mul_eq_mul_div]
      _ ≤ C * V t := ih _ half limit (by linarith only [lt]) (by linarith only [bound])

end Kahler
