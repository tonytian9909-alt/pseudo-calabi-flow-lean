module

public import Kahler.Sobolev.MorreyRadial
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Choice of real Morrey exponents in complex dimension n -/
@[expose] public section
namespace Kahler.ComplexCover
open Morrey

variable {n : ℕ} {q α β : ℝ}

theorem morrey_exponent (n : ℕ) (q : ℝ) :
    exponent (Fin n → ℂ) q = 1 - 2 * (n : ℝ) / q := by
  simp [exponent, Module.finrank_pi_fintype, Complex.finrank_real_complex, mul_comm]

theorem morrey_orders (hn : 0 < n) (hb : 0 < β) (lt : β < 1) :
    ∃ q α : ℝ, 2 * (n : ℝ) < q ∧ β < α ∧ α < 1 ∧ α = 1 - 2 * (n : ℝ) / q := by
  let α := (β + 1) / 2
  have lo : β < α := by unfold α; linarith
  have hi : α < 1 := by unfold α; linarith
  have pos : 0 < 1 - α := sub_pos.mpr hi
  have dim : 0 < 2 * (n : ℝ) := by positivity
  refine ⟨2 * (n : ℝ) / (1 - α), α, (lt_div_iff₀ pos).mpr ?_, lo, hi, ?_⟩
  · exact (mul_lt_of_lt_one_right dim (sub_lt_self _ (hb.trans lo)))
  · rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ dim.ne', sub_sub_cancel]

theorem morrey_lt_one (hn : 0 < n) (hq : 2 * (n : ℝ) < q) (gap : α ≤ 1 - 2 * (n : ℝ) / q) :
    α < 1 := by
  have dim : 0 < 2 * (n : ℝ) := by positivity
  exact gap.trans_lt (sub_lt_self _ (div_pos dim (dim.trans hq)))

end Kahler.ComplexCover
