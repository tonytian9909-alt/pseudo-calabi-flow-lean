module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Smooth positive test functions for Moser iteration

The shift by one keeps all real powers away from zero. The nonnegative
second derivative of soft supplies an extra term with a favorable sign.
-/
@[expose] public section
noncomputable section
namespace Kahler.Moser

def soft (t : ℝ) := 1 + Real.log (1 + Real.exp t)
def dsoft (t : ℝ) := Real.exp t / (1 + Real.exp t)
def ddsoft (t : ℝ) := Real.exp t / (1 + Real.exp t)^2

theorem soft_one (t : ℝ) : 1 ≤ soft t :=
  le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (Real.exp_pos t).le))

theorem soft_pos (t : ℝ) : 0 < soft t := zero_lt_one.trans_le (soft_one t)

theorem le_soft (t : ℝ) : t ≤ soft t := by
  have h := Real.log_le_log (Real.exp_pos t) (le_add_of_nonneg_left zero_le_one)
  rw [Real.log_exp] at h
  exact h.trans (le_add_of_nonneg_left zero_le_one)

theorem soft_le {t : ℝ} (ht : t ≤ 0) : soft t ≤ 2 := by
  have h := Real.log_one_add_le_self (x := Real.exp t) (by linarith [Real.exp_pos t])
  unfold soft
  linarith only [h, Real.exp_le_one_iff.mpr ht]

theorem dsoft_nonneg (t : ℝ) : 0 ≤ dsoft t := by unfold dsoft; positivity

theorem dsoft_le_one (t : ℝ) : dsoft t ≤ 1 := by
  rw [dsoft, div_le_iff₀ (by positivity), one_mul]
  exact le_add_of_nonneg_left zero_le_one

theorem ddsoft_nonneg (t : ℝ) : 0 ≤ ddsoft t := by unfold ddsoft; positivity

theorem hasDerivAt_soft (t : ℝ) : HasDerivAt soft (dsoft t) t :=
  (((Real.hasDerivAt_exp t).const_add 1).log (by positivity)).const_add 1

theorem hasDerivAt_dsoft (t : ℝ) : HasDerivAt dsoft (ddsoft t) t := by
  have h := Real.hasDerivAt_exp t
  have d := h.div (h.const_add 1) (by positivity)
  rw [show Real.exp t * (1 + Real.exp t) - Real.exp t * Real.exp t = Real.exp t by ring] at d
  exact d

theorem continuous_soft : Continuous soft :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_soft t).continuousAt

theorem continuous_dsoft : Continuous dsoft :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_dsoft t).continuousAt

theorem continuous_ddsoft : Continuous ddsoft :=
  Real.continuous_exp.div ((continuous_const.add Real.continuous_exp).pow 2)
    (fun _ => by positivity)

/-- Use f = soft^(p−1) * dsoft as the test in the integration by parts. -/
theorem soft_test (p : ℝ) (hp : 2 ≤ p) :
    ∃ f f' : ℝ → ℝ, (∀ t, HasDerivAt f (f' t) t) ∧ Continuous f' ∧
      (∀ t, 0 ≤ f t) ∧ (∀ t, f t ≤ (soft t)^(p-1)) ∧
      ∀ t, (p-1)*(soft t)^(p-2)*(dsoft t)^2 ≤ f' t := by
  refine ⟨fun t => soft t^(p-1) * dsoft t,
    fun t => (p-1)*soft t^(p-2)*dsoft t^2 + soft t^(p-1)*ddsoft t, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    have h := ((hasDerivAt_soft t).rpow_const (p := p-1)
      (Or.inl (soft_pos t).ne')).mul (hasDerivAt_dsoft t)
    rw [show p-1-1 = p-2 by ring] at h
    convert h using 1
    ring
  · have h₁ := continuous_soft.rpow_const (p := p-1) (fun _ => Or.inr (by linarith))
    have h₂ := continuous_soft.rpow_const (p := p-2) (fun _ => Or.inr (by linarith))
    exact ((continuous_const.mul h₂).mul (continuous_dsoft.pow 2)).add (h₁.mul continuous_ddsoft)
  · exact fun t => mul_nonneg (Real.rpow_nonneg (soft_pos t).le _) (dsoft_nonneg t)
  · exact fun t => mul_le_of_le_one_right (Real.rpow_nonneg (soft_pos t).le _) (dsoft_le_one t)
  · exact fun t => le_add_of_nonneg_right
      (mul_nonneg (Real.rpow_nonneg (soft_pos t).le _) (ddsoft_nonneg t))

end Kahler.Moser
