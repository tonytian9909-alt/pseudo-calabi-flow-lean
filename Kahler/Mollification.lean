module

public import Kahler.Modulus
import Mathlib.Tactic.Linarith

/-! # Quantitative mollification of uniformly approximable functions

The smoothing hypothesis is imposed only on the continuous approximants.
The function being approximated needs a uniform bound and a single
tolerance. The estimates for the first and second derivatives have the
same constant for every admissible scale.
-/

@[expose] public section
noncomputable section
namespace Kahler

variable {X : Type*} [PseudoMetricSpace X]

/-- An abstract spatial smoothing estimate with a fixed radius. In the
geodesic application d₁ and d₂ denote pointwise sizes of the background
gradient and Hessian. No time regularity is assumed. -/
structure GeodesicMollifier (X : Type*) [PseudoMetricSpace X] where
  smooth : (X → ℝ) → Prop
  d₁ : (X → ℝ) → X → ℝ
  d₂ : (X → ℝ) → X → ℝ
  radius : ℝ
  radius_pos : 0 < radius
  C : ℝ
  nonneg : 0 ≤ C
  mollify : ∀ w, Modulus w → ∀ v : X → ℝ, Continuous v →
    (∀ x y, |v x - v y| ≤ w (dist x y)) → ∀ B : ℝ, 0 ≤ B → (∀ x, |v x| ≤ B) →
    ∀ r : ℝ, 0 < r → r < radius → ∃ a : X → ℝ, smooth a ∧ Continuous a ∧
      (∀ x, |v x - a x| ≤ w r) ∧ (∀ x, d₁ a x ≤ C / r * B) ∧
      (∀ x, d₂ a x ≤ C / r^2 * B)

namespace GeodesicMollifier
variable (m : GeodesicMollifier X) {P v : X → ℝ} {w : ℝ → ℝ} {B δ r : ℝ}

def cost (B δ : ℝ) : ℝ := m.C * (B + δ) + 1

theorem cost_pos (hb : 0 ≤ B) (hd : 0 < δ) : 0 < m.cost B δ :=
  add_pos_of_nonneg_of_pos (mul_nonneg m.nonneg (add_nonneg hb hd.le)) zero_lt_one

/-- Freeze the derivative constant before choosing a smaller tolerance. -/
theorem cost_mono {η : ℝ} (h : δ ≤ η) : m.cost B δ ≤ m.cost B η :=
  add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_right h _) m.nonneg) _

/-- A strict approximation error stays strict after adding the weak
error estimate for mollification. -/
theorem from_approximant (hw : Modulus w) (hd : 0 < δ) (hb : 0 ≤ B)
    (hp : ∀ x, |P x| ≤ B) (cv : Continuous v)
    (hv : ∀ x y, |v x - v y| ≤ w (dist x y)) (he : ∀ x, |P x - v x| < δ)
    (hr : 0 < r) (hr' : r < m.radius) :
    ∃ a : X → ℝ, m.smooth a ∧ Continuous a ∧ (∀ x, |v x - a x| ≤ w r) ∧
      (∀ x, |P x - a x| < δ + w r) ∧
      (∀ x, m.d₁ a x < m.cost B δ / r) ∧ (∀ x, m.d₂ a x < m.cost B δ / r^2) := by
  have hsup (x : X) : |v x| ≤ B + δ := by
    have h := abs_sub_le (v x) (P x) 0
    rw [sub_zero, sub_zero, abs_sub_comm (v x)] at h
    linarith only [h, hp x, he x]
  obtain ⟨a, ha, ca, e, h₁, h₂⟩ := m.mollify w hw v cv hv _ (add_nonneg hb hd.le) hsup r hr hr'
  have hlt {s : ℝ} (hs : 0 < s) : m.C / s * (B + δ) < m.cost B δ / s := by
    rw [div_mul_eq_mul_div]
    exact (div_lt_div_iff_of_pos_right hs).mpr (lt_add_one _)
  exact ⟨a, ha, ca, e, fun x => (abs_sub_le _ (v x) _).trans_lt
    (add_lt_add_of_lt_of_le (he x) (e x)), fun x => (h₁ x).trans_lt (hlt hr),
    fun x => (h₂ x).trans_lt (hlt (sq_pos_of_pos hr))⟩

/-- A uniform estimate for bounded functions admitting a continuous approximant. -/
theorem approximate (hw : Modulus w) (hd : 0 < δ) (hb : 0 ≤ B)
    (hp : ∀ x, |P x| ≤ B) (near : Near w δ P) (hr : 0 < r) (hr' : r < m.radius) :
    ∃ a : X → ℝ, m.smooth a ∧ Continuous a ∧ (∀ x, |P x - a x| < δ + w r) ∧
      (∀ x, m.d₁ a x < m.cost B δ / r) ∧ (∀ x, m.d₂ a x < m.cost B δ / r^2) := by
  obtain ⟨v, cv, hv, he⟩ := near
  obtain ⟨a, ha, ca, _, e, h₁, h₂⟩ := m.from_approximant hw hd hb hp cv hv he hr hr'
  exact ⟨a, ha, ca, e, h₁, h₂⟩

end GeodesicMollifier
end Kahler
