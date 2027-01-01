module

public import PCF.LCMA.Cover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A direct Hölder estimate as a source of admissible scales

For the one-dimensional argument it suffices to use the minimum
of the global oscillation bound and the fixed-background square-root
modulus. This keeps the approximation interface dimension independent.
-/
@[expose] public section
namespace PCF.LCMA

variable {X : Type*} [MetricSpace X]

/-- Choose a single set of spatial scales for the entire family.
The inner radius in the background is (r/J)². -/
theorem decay_of_half_holder [Nonempty X] {J : ℝ} (hj : 0 < J) :
    ∃ s : ScaleParameters, ∀ (u v : X → ℝ) (t : ℝ), 0 < t →
      (∀ M E : ℝ, 0 ≤ M → 0 ≤ E → (∀ x, |v x| ≤ M) → (∀ x, |u x - v x| ≤ E) →
        HolderBound (1/2) (J * (M + t⁻¹ * E)) v) →
      Decay s t u v := by
  let s : ScaleParameters := {
    a := 1/2, θ := 1/2, C := 1, r₀ := 1, b := J⁻¹ ^ 2, κ := 2, P := 0,
    a_pos := by norm_num, a_lt := by norm_num, θ_nn := by norm_num,
    θ_lt := by norm_num, C_nn := zero_le_one, r_pos := zero_lt_one, r_le := le_rfl,
    b_pos := by positivity, κ_pos := by norm_num, P_nn := le_rfl }
  refine ⟨s,?_⟩
  intro u v t ht hold M E bound he err
  obtain ⟨z⟩ := ‹Nonempty X›
  have hm := (abs_nonneg _).trans (bound z)
  let K := t⁻¹ * E
  have hk : 0 ≤ K := mul_nonneg (inv_pos.mpr ht).le he
  refine ⟨fun r => min (2*M) (r*(M+K)), ⟨fun _ _ _ => min_le_left _ _,?_⟩,?_⟩
  · intro r hr hi
    refine (min_le_right _ _).trans ?_
    change 1/2*r*(M+K) ≤ 1/2 * min (2*M) (r*(M+K)) + 1*(1/2*r)*K
    have le : r * M ≤ M := mul_le_of_le_one_left hm hi
    rcases le_total (2*M) (r*(M+K)) with h|h
    · rw [min_eq_left h]
      linarith only [le, hm]
    · rw [min_eq_right h]
      linarith only [mul_nonneg hr.le hk]
  · intro r hr _ x y h
    refine le_min ((abs_sub _ _).trans ((add_le_add (bound x) (bound y)).trans_eq
      (two_mul M).symm)) ((hold M E hm he bound err x y).trans ?_)
    have le : dist x y ^ (1/2 : ℝ) ≤ J⁻¹ * r := by
      rw [← Real.sqrt_eq_rpow]
      apply (Real.sqrt_le_iff).mpr
      refine ⟨by positivity,?_⟩
      change dist x y ≤ J⁻¹ ^ 2 * r ^ (2 : ℝ) at h
      rw [mul_pow]
      simpa only [Real.rpow_two] using h
    have e : J * (M+K) * (J⁻¹*r) = r*(M+K) := by
      rw [mul_mul_mul_comm, mul_inv_cancel₀ hj.ne', one_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_left le (mul_nonneg hj.le (add_nonneg hm hk))).trans_eq e

end PCF.LCMA
