module

public import Kahler.Sobolev.MovingPoincare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From a density moment to the Nash entropy

The density moment uses the background measure. The absolute moment of
the log density uses the moving measure. The negative tail of the latter
is bounded without a lower bound on the density.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory

/-- The tangent inequality for the exponential, scaled to equality at
`t = q / r`. The exponents need not be integers. -/
theorem rpow_le_exp_scaled {q r t : ℝ} (hq : 0 < q) (hr : 0 < r) (ht : 0 ≤ t) :
    t ^ q ≤ (q/r) ^ q * Real.exp (-q) * Real.exp (r*t) := by
  have h : r*t/q ≤ Real.exp (r*t/q - 1) := by
    simpa using Real.add_one_le_exp (r*t/q - 1)
  have h' : t ≤ q/r * Real.exp (r*t/q - 1) := by
    calc
      t = q/r * (r*t/q) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h (div_pos hq hr).le
  have cmp := Real.rpow_le_rpow ht h' hq.le
  rw [Real.mul_rpow (div_pos hq hr).le (Real.exp_pos _).le, ← Real.exp_mul, sub_mul,
    div_mul_cancel₀ _ hq.ne', one_mul, sub_eq_add_neg, Real.exp_add,
    mul_comm (Real.exp (r*t)), ← mul_assoc] at cmp
  exact cmp

/-- Each tail has its own constant. Only the positive tail costs a
factor depending on the gap between the density exponent and one. -/
theorem exp_mul_abs_rpow_le {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (t : ℝ) :
    Real.exp t * |t| ^ q ≤
      q ^ q * Real.exp (-q) + (q/(p-1)) ^ q * Real.exp (-q) * Real.exp (p*t) := by
  rcases le_total 0 t with ht | ht
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [abs_of_nonneg ht]
    apply (mul_le_mul_of_nonneg_left (rpow_le_exp_scaled hq (sub_pos.mpr hp) ht)
      (Real.exp_pos t).le).trans_eq
    rw [mul_left_comm, ← Real.exp_add, show t + (p-1)*t = p*t by ring]
  · have cmp := rpow_le_exp_scaled hq one_pos (neg_nonneg.mpr ht)
    rw [div_one, one_mul] at cmp
    apply le_add_of_le_of_nonneg _ (by positivity)
    rw [abs_of_nonpos ht]
    apply (mul_le_mul_of_nonneg_left cmp (Real.exp_pos t).le).trans_eq
    rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

namespace MovingSlice
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {ν : Measure X}

/-- Absolute log-density moment with respect to the moving probability volume. -/
def nashEntropy (a : MovingSlice ν) (q : ℝ) : ℝ :=
  ∫ x, |a.F x| ^ q ∂a.volume

variable [CompactSpace X] [OpensMeasurableSpace X] [IsProbabilityMeasure ν] {p q B : ℝ}

theorem nashEntropy_le (a : MovingSlice ν) (hp : 1 < p) (hq : 0 < q) :
    a.nashEntropy q ≤
      q ^ q * Real.exp (-q) + (q/(p-1)) ^ q * Real.exp (-q) * a.densityMoment p := by
  have hi := (a.continuous.rexp.mul ((Real.continuous_rpow_const hq.le).comp
    a.continuous.abs)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := ν)
  have hj := (a.continuous.const_mul p).rexp.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) (μ := ν)
  have hk := hj.const_mul ((q/(p-1)) ^ q * Real.exp (-q))
  have hl := integrable_const (μ := ν) (q ^ q * Real.exp (-q))
  unfold nashEntropy densityMoment
  rw [a.integral_volume]
  calc
    _ ≤ _ := integral_mono hi (hl.add hk) (fun x => exp_mul_abs_rpow_le hp hq (a.F x))
    _ = _ := by
      simp only [Pi.add_apply]
      rw [integral_add hl hk, integral_const, integral_const_mul]
      simp

/-- Choose a positive entropy threshold before selecting any slice. -/
theorem uniform_nashEntropy (hp : 1 < p) (hq : 0 < q) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : MovingSlice ν, a.densityMoment p ≤ B → a.nashEntropy q ≤ C := by
  have hgap := sub_pos.mpr hp
  refine ⟨q ^ q * Real.exp (-q) + (q/(p-1)) ^ q * Real.exp (-q) * B,
    by positivity, fun a ha => (a.nashEntropy_le hp hq).trans ?_⟩
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ha (by positivity))

end MovingSlice
end Kahler
