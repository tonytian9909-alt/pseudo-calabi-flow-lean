module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Error bounds, scalar interpolation and completion of squares -/
@[expose] public section
namespace PCF.Estimates

/-- The energy normalization u ↦ u − E(u) costs a factor of at most two
when the energy is 1-Lipschitz in the uniform norm. -/
theorem normalized_error_le {X : Type*} {u w : X → ℝ} {Eu Ew B : ℝ}
    (hu : ∀ x, |u x - w x| ≤ B) (hE : |Eu - Ew| ≤ B) (x : X) :
    |(u x - Eu) - (w x - Ew)| ≤ 2 * B := by
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add (hu x) hE).trans_eq (two_mul B).symm)

/-- Interpolation turns the common order-zero rate into half that rate. -/
theorem half_rate_of_sq {x C δ t : ℝ} (hC : 0 ≤ C)
    (hx : x ^ 2 ≤ C * Real.exp (-δ * t)) :
    x ≤ Real.sqrt C * Real.exp (-(δ / 2) * t) := by
  refine le_of_sq_le_sq (hx.trans_eq ?_) (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
  rw [mul_pow, Real.sq_sqrt hC, sq, ← Real.exp_add]
  ring_nf

/-- A finite initial interval and a shifted exponential tail yield an
estimate for all nonnegative times, without changing the exponent. -/
theorem extend_rate {f : ℝ → ℝ} {s δ B C : ℝ} (hδ : 0 < δ) (hB : 0 ≤ B)
    (hstart : ∀ t, 0 ≤ t → t ≤ s → f t ≤ B)
    (htail : ∀ t, s ≤ t → f t ≤ C * Real.exp (-δ * (t - s))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t → f t ≤ K * Real.exp (-δ * t) := by
  have hmax := hB.trans (le_max_left B C)
  refine ⟨max B C * Real.exp (δ * s), mul_nonneg hmax (Real.exp_pos _).le, ?_⟩
  intro t ht
  rw [mul_assoc, ← Real.exp_add, show δ * s + -δ * t = -δ * (t - s) by ring]
  rcases le_total t s with h | h
  · have he : 1 ≤ Real.exp (-δ * (t - s)) :=
      Real.one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hδ.le)
        (sub_nonpos.mpr h))
    exact (hstart t ht h).trans ((le_max_left B C).trans (le_mul_of_one_le_right hmax he))
  · exact (htail t h).trans (mul_le_mul_of_nonneg_right (le_max_right B C) (Real.exp_pos _).le)

/-- The Cauchy inequality includes the case of zero dissipation. -/
theorem complete_square {w v z : ℝ} (d : ℝ) (hw : 0 ≤ w) (hv : 0 ≤ v) (hc : z^2 ≤ w * v) :
    -v + d * z ≤ d^2 / 4 * w := by
  by_cases hp : v = 0
  · rw [hp, mul_zero] at hc
    have hz : z = 0 := sq_eq_zero_iff.mp (le_antisymm hc (sq_nonneg z))
    rw [hp, hz]
    simp only [neg_zero, mul_zero, add_zero]
    positivity
  · apply (mul_le_mul_iff_right₀ (lt_of_le_of_ne hv (Ne.symm hp))).mp
    linarith only [sq_nonneg (2 * v - d * z), mul_le_mul_of_nonneg_left hc (sq_nonneg d)]

end PCF.Estimates
