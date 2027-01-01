module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The inverse root of a positive capacity

The normalization and the comparison with volume use the same degree.
No regularity or geometric properties of the capacity are required.
-/
@[expose] public section
noncomputable section
namespace Kahler.InverseCapacity

def radius (N : ℕ) (c : ℝ) : ℝ := (1 / c) ^ (N : ℝ)⁻¹

theorem radius_pos (N : ℕ) {c : ℝ} (hc : 0 < c) : 0 < radius N c :=
  Real.rpow_pos_of_pos (one_div_pos.mpr hc) _

theorem normalized {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : 0 < c) :
    radius N c ^ N * c = 1 := by
  rw [radius, Real.rpow_inv_natCast_pow (one_div_pos.mpr hc).le hN.ne',
    div_mul_cancel₀ _ hc.ne']

/-- Cancel the positive level before taking the inverse root. -/
theorem le_radius {N : ℕ} (hN : 0 < N) {c x : ℝ} (hc : 0 < c) (hx : 0 < x)
    (bound : x ^ (N + 1) * c ≤ x) : x ≤ radius N c := by
  rw [pow_succ', mul_assoc, mul_le_iff_le_one_right hx] at bound
  apply (pow_le_pow_iff_left₀ hx.le (radius_pos N hc).le hN.ne').mp
  exact le_of_mul_le_mul_right (bound.trans_eq (normalized hN hc).symm) hc

/-- The scale factor is the Nth root of C, with no loss of constant. -/
theorem scale_bound {N : ℕ} (hN : 0 < N) {c C v : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hv : 0 < v) (bound : c ≤ C / v) :
    v ^ (N : ℝ)⁻¹ ≤ C ^ (N : ℝ)⁻¹ * radius N c := by
  rw [radius, ← Real.mul_rpow hC.le (one_div_pos.mpr hc).le, mul_one_div]
  apply Real.rpow_le_rpow hv.le _ (inv_pos.mpr (Nat.cast_pos.mpr hN)).le
  rwa [le_div_iff₀ hc, mul_comm, ← le_div_iff₀ hv]

end Kahler.InverseCapacity
