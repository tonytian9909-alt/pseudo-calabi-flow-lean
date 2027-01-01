module

public import PCF.W1pEstimate.Evolution.PressureYoung
public import Kahler.MomentEvolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Time weights for the gradient moment

Cheng–Tian (4.172)–(4.173).

We apply Young's inequality to t u *before* integrating. This avoids the
equality printed in (4.172), where Hölder gives only a one-sided inequality
and the volume matters. The initial value of the moment need not be uniform.
-/

@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Pressure
open MeasureTheory Set

/-- Time exponent in (4.172). Lemma 4.11 uses 1 + n q at q = n(p+1). -/
def exponent (n p : ℝ) : ℝ := 1 + n * (n * (p+1))

theorem exponent_large {n p : ℝ} (hn : 1 ≤ n) (hp : 0 ≤ p) :
    p + 1 ≤ exponent n p := by
  have h : p+1 ≤ n * (p+1) := le_mul_of_one_le_left (by positivity) hn
  have h' := h.trans (le_mul_of_one_le_left (by linarith) hn)
  unfold exponent
  linarith

export Kahler.TimeWeight (integrate moment_time young_time)

/-- Remark 4.15. Passing to the unweighted estimate on any interior window
can use a lower real exponent q, e.g. when the large exponent depends on B. -/
theorem interior {p q γ ε t s G Y K : ℝ} (hγ : 0 ≤ γ)
    (he : 0 < ε) (ht : s + ε ≤ t) (hG : G ^ p ≤ Y)
    (hY : (t-s) ^ γ * Y ≤ K) (hq : 0 ≤ q) (hqp : q ≤ p)
    (hn : 0 ≤ G) : G ^ q ≤ max 1 (K / ε ^ γ) := by
  rcases le_total G 1 with h | h
  · exact (Real.rpow_le_one hn h hq).trans (le_max_left _ _)
  apply (Real.rpow_le_rpow_of_exponent_le h hqp).trans
  apply le_trans _ (le_max_right _ _)
  rw [le_div_iff₀ (Real.rpow_pos_of_pos he _), mul_comm]
  exact (mul_le_mul (Real.rpow_le_rpow he.le (by linarith : ε ≤ t-s) hγ)
    hG (Real.rpow_nonneg hn _) (by exact Real.rpow_nonneg (by linarith) _)).trans hY

end PCF.ContinuationEstimates.Pressure
