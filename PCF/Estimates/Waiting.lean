module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Pointwise estimates after waiting, (3.42)–(3.44) of arXiv:2610.34340

The time variable is elapsed time from the first waiting cutoff.
Pressure and entropy have separate bounds D and B. Only the fixed
Ricci bound M and window length L enter the multiplier of the potential.
-/
@[expose] public section
noncomputable section
namespace PCF.Estimates.Waiting

/-- The parabolic operator on tF + cφ, with T the inverse trace,
r the trace of background Ricci and R the average scalar curvature. -/
def residual (t c F P E n R T r : ℝ) :=
  (1 + c) * F + c * (P - E - n) + t * (R - r) + c * T

def cost (A n L D B R : ℝ) := A * (D + B + n) + L * |R|

/-- The trace cancels in the upper bound. At least one copy remains
in the lower bound. Both signs use only a lower bound on pressure
and an upper bound on entropy. -/
theorem residual_bounds {n L M D B R A t F P E T r : ℝ}
    (hn : 0 < n) (hm : 0 ≤ M) (ha : 1 + L * M ≤ A)
    (ht : 0 ≤ t) (htL : t ≤ L) (hp : -D ≤ P) (he : E ≤ B)
    (hr : |r| ≤ M * T) (trace : n * Real.exp (-F / n) ≤ T) :
    residual t (-A) F P E n R T r ≤ -(A - 1) * F + cost A n L D B R ∧
    (A + 1) * F + n * Real.exp (-F / n) - cost A n L D B R ≤
      residual t A F P E n R T r := by
  have hT := (mul_pos hn (Real.exp_pos _)).le.trans trace
  have hL := ht.trans htL
  have hA : 0 ≤ A := (add_nonneg zero_le_one (mul_nonneg hL hm)).trans ha
  have pressure : -(A * (D + B + n)) ≤ A * (P - E - n) := by
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith only [hp, he]) hA
  have average : |t * R| ≤ L * |R| := by
    rw [abs_mul, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_right htL (abs_nonneg _)
  have ricci : |t * r| ≤ L * (M * T) := by
    rw [abs_mul, abs_of_nonneg ht]
    exact mul_le_mul htL hr (abs_nonneg _) hL
  obtain ⟨a₁,a₂⟩ := abs_le.mp average
  obtain ⟨r₁,r₂⟩ := abs_le.mp ricci
  have absorb := mul_le_mul_of_nonneg_right ha hT
  unfold residual cost
  constructor
  · linarith only [pressure, a₂, r₁, absorb, hT]
  · linarith only [pressure, a₁, r₂, absorb, trace]

/-- A tangent to the exponential of slope q absorbs a negative linear
term, with the explicit loss nq². -/
theorem exp_absorb {n q : ℝ} (hn : 0 < n) (hq : 0 < q) (F : ℝ) :
    -(q * F) ≤ n * Real.exp (-F / n) + n * q ^ 2 := by
  have tangent := Real.add_one_le_exp (-F / n - Real.log q)
  rw [Real.exp_sub, Real.exp_log hq, le_div_iff₀ hq] at tangent
  have h : q * (-F / n) ≤ Real.exp (-F / n) + q ^ 2 := by
    linarith only [tangent, hq, mul_le_mul_of_nonneg_left (Real.log_le_self hq.le) hq.le]
  have e := mul_le_mul_of_nonneg_left h hn.le
  rwa [mul_left_comm n q, mul_div_cancel₀ _ hn.ne', mul_neg, mul_add] at e

/-- Choose A = 2 + LM before taking either extremum. The pointwise
bound K is independent of the initial density and of the time origin. -/
theorem extrema {n L M D B : ℝ} (hn : 0 < n) (hl : 0 < L) (hm : 0 ≤ M)
    (hd : 0 ≤ D) (hb : 0 ≤ B) (R : ℝ) :
    ∃ A K : ℝ, 0 < A ∧ 0 ≤ K ∧ ∀ t F P E T r : ℝ, 0 ≤ t → t ≤ L →
      |P| ≤ D → |E| ≤ B → |r| ≤ M * T → n * Real.exp (-F / n) ≤ T →
      (0 ≤ residual t (-A) F P E n R T r → F ≤ K) ∧
      (residual t A F P E n R T r ≤ 0 → -K ≤ F) := by
  let A := 2 + L * M
  have ha : 2 ≤ A := le_add_of_nonneg_right (mul_nonneg hl.le hm)
  have pos : 0 < A := by linarith only [ha]
  have co : 0 ≤ cost A n L D B R := by
    unfold cost
    positivity
  have loss : 0 ≤ n * (A + 2) ^ 2 := by positivity
  refine ⟨A, cost A n L D B R + n * (A + 2) ^ 2, pos, add_nonneg co loss, ?_⟩
  intro t F P E T r ht htL hp he hr trace
  obtain ⟨upper, lower⟩ := residual_bounds (A := A) (F := F) (R := R) hn hm
    (by unfold A; linarith) ht htL (abs_le.mp hp).1 (abs_le.mp he).2 hr trace
  constructor
  · intro h
    rcases le_total F 0 with nonpos | nonneg
    · exact nonpos.trans (add_nonneg co loss)
    linarith only [upper, h, loss, mul_le_mul_of_nonneg_right ha nonneg]
  · intro h
    linarith only [lower, h, exp_absorb hn (q := A + 2) (by positivity) F]

end PCF.Estimates.Waiting
