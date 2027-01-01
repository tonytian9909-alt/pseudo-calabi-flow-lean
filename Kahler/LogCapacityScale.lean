module

public import Kahler.Pluripotential.InverseCapacity
import Mathlib.Tactic.Ring

/-! # Inverse capacity at geometrically decreasing scales

The first logarithm is evaluated at the original radius. A contraction
by q adds at most -2 log q to it. This keeps the loss linear in the
scale index even when the contracted radius is extremely small.
-/
@[expose] public section
namespace Kahler.InverseCapacity
open Real

variable {m j : ℕ} {α r k s A B c t q : ℝ}

/-- The degree of the lower bound cancels the degree of the inverse
root, without a dimension-dependent relaxation. -/
theorem radius_le_of_div_pow (hm : 0 < m) (hA : 0 < A) (ht : 0 < t)
    (lower : A / t ^ m ≤ c) : radius m c ≤ radius m A * t := by
  have pos := (div_pos hA (pow_pos ht m)).trans_le lower
  have pr := radius_pos m hA
  apply (pow_le_pow_iff_left₀ (radius_pos m pos).le (mul_pos pr ht).le hm.ne').mp
  apply le_of_mul_le_mul_right _ pos
  rw [normalized hm pos,mul_pow,mul_assoc,mul_comm (t^m) c]
  exact (normalized hm hA).symm.trans_le (mul_le_mul_of_nonneg_left
    ((div_le_iff₀ (pow_pos ht m)).mp lower) (pow_pos pr m).le)

/-- Compare before taking logarithms, keeping the additive 1. -/
theorem log_contraction (ht : 0 < t) (hB : 0 < B) (hq : 0 < q) (hq₁ : q ≤ 1) :
    log (1 + B / (t * q) ^ 2) ≤ log (1 + B / t ^ 2) - 2 * log q := by
  have p := add_pos zero_lt_one (div_pos hB (sq_pos_of_pos (mul_pos ht hq)))
  have ps := sq_pos_of_pos hq
  have eq : log (q ^ 2) = 2 * log q := by rw [log_pow,Nat.cast_ofNat]
  rw [le_sub_iff_add_le,← eq,← log_mul p.ne' ps.ne']
  apply log_le_log (mul_pos p ps)
  rw [add_mul,one_mul,mul_pow,div_mul_eq_div_div,div_mul_cancel₀ _ ps.ne']
  exact add_le_add_left (pow_le_one₀ hq.le hq₁) _

/-- Before absorbing the intercept, this estimate is valid also at j = 0. -/
theorem log_geometric_scale (ha : 0 < α) (ha₁ : α ≤ 1) (hr : 0 < r) (hk : 0 < k)
    (hs : 0 < s) (hB : 0 < B) (j : ℕ) :
    log (1 + B / (k * (α ^ j * r) ^ s) ^ 2) ≤
      log (1 + B / (k * r ^ s) ^ 2) - 2 * s * log α * (j : ℝ) := by
  have h := pow_pos ha j
  have pt := mul_pos hk (rpow_pos_of_pos hr s)
  rw [mul_rpow h.le hr.le,mul_comm ((α ^ j) ^ s),← mul_assoc]
  refine (log_contraction pt hB (rpow_pos_of_pos h s)
    (rpow_le_one h.le (pow_le_one₀ ha.le ha₁) hs.le)).trans_eq ?_
  rw [log_rpow h,log_pow]
  ring

private theorem log_ratio_pos (hB : 0 < B) (ht : 0 < t) : 0 < log (1 + B / t ^ 2) :=
  log_pos (lt_add_of_pos_right _ (div_pos hB (sq_pos_of_pos ht)))

/-- An explicit linear bound, with the entire initial logarithm in
the coefficient and no dependence on the terminal scale. -/
theorem radius_le_log_scale (hm : 0 < m) (ha : 0 < α) (ha₁ : α ≤ 1) (hr : 0 < r)
    (hk : 0 < k) (hs : 0 < s) (hA : 0 < A) (hB : 0 < B) (hj : 1 ≤ j)
    (lower : A / log (1 + B / (k * (α ^ j * r) ^ s) ^ 2) ^ m ≤ c) :
    radius m c ≤ radius m A * (log (1 + B / (k * r ^ s) ^ 2) - 2 * s * log α) * (j : ℝ) := by
  have init := log_ratio_pos hB (mul_pos hk (rpow_pos_of_pos hr s))
  have pt := mul_pos hk (rpow_pos_of_pos (mul_pos (pow_pos ha j) hr) s)
  refine (radius_le_of_div_pow hm hA (log_ratio_pos hB pt) lower).trans ?_
  rw [mul_assoc,sub_mul]
  exact mul_le_mul_of_nonneg_left ((log_geometric_scale ha ha₁ hr hk hs hB j).trans
    (sub_le_sub_right (le_mul_of_one_le_right init.le (Nat.one_le_cast.mpr hj)) _))
    (radius_pos m hA).le

/-- The coefficient of j is fixed by the background data alone. The
initial radius may be any positive number, even larger than one. -/
theorem log_capacity_scale (hm : 0 < m) (ha : 0 < α) (ha₁ : α < 1) (hr : 0 < r)
    (hk : 0 < k) (hs : 0 < s) (hA : 0 < A) (hB : 0 < B) :
    ∃ L : ℝ, 0 < L ∧ ∀ j : ℕ, 1 ≤ j → ∀ c : ℝ,
      A / log (1 + B / (k * (α ^ j * r) ^ s) ^ 2) ^ m ≤ c →
        radius m c ≤ L * (j : ℝ) := by
  have init := log_ratio_pos hB (mul_pos hk (rpow_pos_of_pos hr s))
  have slope := mul_neg_of_pos_of_neg (mul_pos zero_lt_two hs) (log_neg ha ha₁)
  have pr := radius_pos m hA
  exact ⟨radius m A * (log (1 + B / (k * r ^ s) ^ 2) - 2 * s * log α),
    mul_pos pr (sub_pos.mpr (slope.trans init)),fun _ hj _ =>
      radius_le_log_scale hm ha ha₁.le hr hk hs hA hB hj⟩

end Kahler.InverseCapacity
