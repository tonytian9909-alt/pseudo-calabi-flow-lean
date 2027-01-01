module

public import Kahler.Diagonal
public import Kahler.QuadraticAbsorption
import Mathlib.Tactic.Linarith

/-! # Gradient, Hessian and trace comparisons independent of the evolution -/
@[expose] public section
namespace PCF.ContinuationEstimates.Static
open Kahler

/-- (4.69) from the same trace inequality used in Chen–Cheng I. -/
theorem gradient_gain {n : ℕ} (hn : 0 < n) {a b : Fin n → ℝ} {T F B l : ℝ}
    (pos : ∀ i, 0 < a i) (hb : ∀ i, 0 ≤ b i) (det : ∏ i, a i = Real.exp F)
    (tr : ∑ i, (a i)⁻¹ = T) (hf : F ≤ B) (hl : 1 ≤ l) :
    (Real.exp (-B))^((n : ℝ)⁻¹)/2 * (∑ i, b i)^((n : ℝ)⁻¹) ≤
      l/2*T + (∑ i, b i/a i)/2 := by
  have ht : 0 ≤ T := (Finset.sum_nonneg fun j _ => (inv_pos.mpr (pos j)).le).trans_eq tr
  have h := Diagonal.gradient_power pos det tr hn hb
  have hs := Finset.sum_nonneg (s := Finset.univ) fun i _ => hb i
  rw [Real.mul_rpow (Real.exp_pos _).le hs] at h
  have he := Real.rpow_le_rpow (Real.exp_pos _).le (Real.exp_le_exp.mpr (neg_le_neg hf))
    (show 0 ≤ (n : ℝ)⁻¹ by positivity)
  linarith only [h, mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hs ((n : ℝ)⁻¹)),
    mul_le_mul_of_nonneg_right hl ht]

/-- (4.75) for each diagonal eigenvalue a = 1 + φᵢᵢ. -/
theorem diagonal_hessian {a : ℝ} (ha : 0 < a) : a - 2 ≤ (a-1)^2/a :=
  (le_div_iff₀ ha).mpr (by linarith)

/-- (4.76)–(4.80). Cross terms are signed contributions to L, after
division by exp(H). The Gram bound is for the pure Hessian only. -/
theorem gradient_cross {G B X Y S A J Z G₁ C b ε : ℝ}
    (ha : 0 ≤ A) (hg : 0 ≤ G) (hs : 0 ≤ S) (hy : 0 ≤ Y)
    (hj : 0 ≤ J) (hz : Z^2 ≤ (A*G)*J)
    (h₁ : 2*b*B*ε ≤ b) (h₂ : 2*b*B/ε ≤ 1/2)
    (hm : G₁ ≤ C*G + 2*b*B*ε*(Y*G) + 2*b*B/ε*S + A + X) :
    2*Z + G₁ ≤ A*G + J + C*G + b*Y*G + S/2 + A + X := by
  have h := complete_square zero_lt_one (mul_nonneg ha hg) hj hz
  linarith only [h, hm, mul_le_mul_of_nonneg_right h₁ (mul_nonneg hy hg),
    mul_le_mul_of_nonneg_right h₂ hs]

/-- (4.170) on the eigenvalues of ω_φ relative to ω₀. No diagonalization
is assumed beyond the trace and determinant identities in the application. -/
theorem inverse_trace {n : ℕ} {B F : ℝ} {e : Fin n → ℝ}
    (he : ∀ i, 0 < e i) (hd : ∏ i, e i = Real.exp F) (hf : |F| ≤ B) :
    1 + ∑ i, (e i)⁻¹ ≤ (1 + n * Real.exp B) * ((∑ i, e i) ^ (n : ℝ) + 1) := by
  let T := ∑ i, e i
  have hT : 0 ≤ T := Finset.sum_nonneg (fun i _ => (he i).le)
  have hp : T^(n-1) ≤ T^n + 1 := by
    rcases le_total T 1 with h | h
    · exact (pow_le_one₀ hT h).trans (le_add_of_nonneg_left (pow_nonneg hT _))
    · exact (pow_le_pow_right₀ h (Nat.sub_le n 1)).trans (le_add_of_nonneg_right zero_le_one)
  have hs := (Kahler.Diagonal.dual_trace he hd).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((neg_le_abs F).trans hf))
      (Nat.cast_nonneg n)) hp (pow_nonneg hT _) (by positivity))
  rw [Real.rpow_natCast]
  change 1 + _ ≤ _ * (T ^ n + 1)
  linarith only [hs, pow_nonneg hT n]


/-- (4.104) in a form valid even for n = 1. The bounded exponential
factor E is included before taking the root. -/
theorem trace_gain {n : ℕ} {F B E u : ℝ} {a : Fin n → ℝ}
    (hn : 0 < n) (ha : ∀ i, 0 < a i) (det : ∏ i, a i = Real.exp F)
    (hf : F ≤ B) (he : 0 ≤ E) (hu : 0 ≤ u) (hs : u ≤ E * ∑ i, a i) :
    u ^ (n : ℝ)⁻¹ ≤ (E*n*Real.exp B) ^ (n : ℝ)⁻¹ * ((∑ i, (a i)⁻¹) + 1) := by
  let T := ∑ i, (a i)⁻¹
  have ht : 0 ≤ T := Finset.sum_nonneg fun i _ => (inv_pos.mpr (ha i)).le
  have h₁ : (∑ i, a i) ≤ n * (Real.exp F * T^(n-1)) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      using Finset.sum_le_sum (s := Finset.univ) fun i _ => Diagonal.entry ha det (rfl : _ = T) i
  have h₂ : T^(n-1) ≤ (T+1)^n :=
    (pow_le_pow_left₀ ht (by linarith : T ≤ T+1) _).trans
      (pow_le_pow_right₀ (by linarith) (Nat.sub_le n 1))
  have h₃ : u ≤ (E*n*Real.exp B) * (T+1)^(n : ℝ) := by
    rw [Real.rpow_natCast, mul_assoc, mul_assoc]
    exact hs.trans (mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (Real.exp_le_exp.mpr hf) h₂ (pow_nonneg ht _) (Real.exp_pos _).le)
      (Nat.cast_nonneg n))) he)
  have h := Real.rpow_le_rpow hu h₃ (show 0 ≤ (n : ℝ)⁻¹ by positivity)
  rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_rpow_inv
    (by positivity : 0 ≤ T+1) (by positivity : (n : ℝ) ≠ 0)] at h
  exact h

end PCF.ContinuationEstimates.Static
