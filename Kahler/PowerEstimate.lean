module

public import Kahler.Sobolev.MomentIteration
public import Kahler.Sublevel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From Dirichlet estimates on powers to a supremum bound

Keep the first moment at p = 2 for the Poincaré step, then replace
p − 1 by p in the Sobolev iteration. The sublevel mass α is measured
in the same probability measure as the Dirichlet form.
-/
@[expose] public section
noncomputable section
namespace Kahler.Moser
open MeasureTheory

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X]
  [OpensMeasurableSpace X] {ν : Measure X}
  {a : MovingSlice ν} {P χ C A α : ℝ} {u : X → ℝ}

def upper (P χ C A α : ℝ) :=
  Real.exp (rate χ (max 1 (C*(A+1))) (secondBound (P*(A*2)) 2 α))

theorem bound_of_powers [a.volume.IsOpenPosMeasure]
    (hP : 0 ≤ P) (hχ : 1 < χ) (hC : 0 ≤ C) (hA : 0 ≤ A) (hα : 0 < α)
    (pi : a.Poincare P) (sob : a.Sobolev χ C) (hu : ∀ x, 1 ≤ u x)
    (mass : α ≤ a.volume.real {x | u x ≤ 2})
    (powers : ∀ p : ℝ, 2 ≤ p → let v := fun x => u x ^ (p/2)
      a.Admissible v ∧ a.energy v ≤ A*p*moment a.volume (p-1) u)
    (x : X) : u x ≤ upper P χ C A α := by
  have hn (y) := zero_le_one.trans (hu y)
  have pair := powers 2 le_rfl
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_self, Real.rpow_one,
    show (2 : ℝ) - 1 = 1 by norm_num, moment] at pair
  have h₂ := second_le_of_sublevel (K := P*(A*2)) pair.1.2.1 hn hα (by positivity) mass ((pi u pair.1).trans (by
      rw [mul_assoc P]
      exact mul_le_mul_of_nonneg_left pair.2 hP))
  refine bound pair.1.2.1 hn hχ (le_max_left _ _) h₂ ?_ x
  intro p hp
  let v := fun y => u y ^ (p/2)
  obtain ⟨had, he⟩ := powers p hp
  have h := sob v had
  have hq (y) : |v y| ^ (2*χ) = u y ^ (p*χ) := by
    rw [abs_of_nonneg (show 0 ≤ v y from Real.rpow_nonneg (hn _) _)]
    dsimp only [v]
    rw [← Real.rpow_mul (hn y), show p / 2 * (2*χ) = p*χ by ring]
  have hsq (y) : v y ^ 2 = u y ^ p := by
    dsimp only [v]
    rw [← Real.rpow_mul_natCast (hn y), Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num)]
  simp only [moment, hq, hsq] at h
  have hp₁ : 0 ≤ p-1 := by linarith
  have hp₀ : 0 ≤ p := by linarith
  have hl : moment a.volume (p-1) u ≤ moment a.volume p u :=
    integral_mono (integrable_pow pair.1.2.1 hp₁) (integrable_pow pair.1.2.1 hp₀)
      fun y => Real.rpow_le_rpow_of_exponent_le (hu y) (by linarith)
  have hm := moment_nonneg a.volume p hn
  refine h.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (he.trans (mul_le_mul_of_nonneg_left hl (mul_nonneg hA hp₀))) le_rfl)
      hC).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right 1 _) hp₀) hm)
  change C * (A*p*moment a.volume p u + moment a.volume p u) ≤ _
  linarith only [mul_nonneg (mul_nonneg hC hp₁) hm]

end Kahler.Moser
