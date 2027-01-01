module

public import LCMA.Trace
public import PCF.W1pEstimate.Modulus
import Mathlib.Tactic.Linarith

/-!
# From trace estimates to the pressure modulus (6.3)
The mean-zero condition for the moving measure is used only through the
existence of a nonpositive and a nonnegative value of the pressure.
-/

@[expose] public section
namespace PCF.Flow

open LCMA

variable {H X : Type*} [PseudoMetricSpace X]

/-- Inputs to (6.3). The trace lower bound is the pointwise AM–GM estimate. -/
structure Pressure (H X : Type*) extends Family H X where
  P : H → X → ℝ
  ric : H → X → ℝ
  Rbar : ℝ
  n : ℕ
  dimPos : 0 < n
  equation : ∀ h, solves h (P h) (fun x => Rbar - ric h x)
  shift : ∀ h u f c, solves h u f → solves h (fun x => u x - c) f
  center : ∀ u : X → ℝ, mean (fun x => u x - mean u) = 0
  signs : ∀ h, (∃ x, P h x ≤ 0) ∧ (∃ x, 0 ≤ P h x)
  ricBound : ∃ L : ℝ, 0 ≤ L ∧ ∀ h x, |ric h x| ≤ L * trace h x
  traceLower : ∀ h x, (n : ℝ) * Real.exp (-F h x / n) ≤ trace h x

export PCF.ContinuationEstimates (CommonModulus)

variable (d : Pressure H X)

omit [PseudoMetricSpace X] in
theorem Pressure.forcing (B : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h, (∀ x, |d.F h x| ≤ B) →
      ∀ x, |d.Rbar - d.ric h x| ≤ K * d.trace h x := by
  obtain ⟨L, hL, hr⟩ := d.ricBound
  have hn : 0 < (d.n : ℝ) := by exact_mod_cast d.dimPos
  let m := (d.n : ℝ) * Real.exp (-B / d.n)
  have hm : 0 < m := mul_pos hn (Real.exp_pos _)
  refine ⟨|d.Rbar| / m + L, by positivity, ?_⟩
  intro h hF x
  have low : m ≤ d.trace h x := by
    apply le_trans _ (d.traceLower h x)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg (abs_le.mp (hF x)).2) hn.le)) hn.le
  have aux := mul_le_mul_of_nonneg_left low (div_nonneg (abs_nonneg d.Rbar) hm.le)
  rw [div_mul_cancel₀ _ hm.ne'] at aux
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add aux (hr h x))

/-- Normalize for ν first. Recover the unshifted sup bound via the signs for ωⁿ. -/
theorem Pressure.estimate (hr : TraceEstimate d.toFamily) (B : ℝ) (hb : 0 ≤ B) :
    ∃ β C : ℝ, 0 < β ∧ β < 1 ∧ 0 ≤ C ∧
      ∀ h, (∀ x, |d.F h x| ≤ B) →
        (∀ x, |d.P h x| ≤ 2 * C) ∧ HolderBound β C (d.P h) := by
  obtain ⟨β, C, hβ, hβ₁, hc, est⟩ := hr B hb
  obtain ⟨K, hK, hf⟩ := d.forcing B
  refine ⟨β, C*K, hβ, hβ₁, mul_nonneg hc hK, ?_⟩
  intro h hF
  obtain ⟨hs, hh⟩ := est h hF _ _ (d.center (d.P h))
    (d.shift h _ _ _ (d.equation h)) K hK (hf h hF)
  refine ⟨?_, hh.unshift⟩
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := d.signs h
  intro z
  have a := abs_le.mp (hs x)
  have b := abs_le.mp (hs y)
  have c := abs_le.mp (hs z)
  apply abs_le.mpr
  constructor <;> linarith

theorem Pressure.modulus (hr : TraceEstimate d.toFamily) {S : Set H} {B : ℝ}
    (hb : 0 ≤ B) (hF : ∀ h ∈ S, ∀ x, |d.F h x| ≤ B) : CommonModulus d.P S := by
  obtain ⟨β, C, hp, _, hc, h⟩ := d.estimate hr B hb
  exact ContinuationEstimates.CommonModulus.of_power hp hc
    (fun g hg => (h g (hF g hg)).2.continuous hp) (fun g hg => (h g (hF g hg)).2)

end PCF.Flow
