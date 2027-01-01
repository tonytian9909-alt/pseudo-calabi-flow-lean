module

public import Kahler.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Moser iteration for a linear loss in the moment order

Subtract an affine function of the iteration index from the exponential
envelope. This accounts for the loss without an infinite product.
-/
@[expose] public section
noncomputable section
namespace Kahler.Moser
open MeasureTheory

variable {χ C D : ℝ}

def slope (χ : ℝ) := χ * Real.log χ / (χ-1)
def offset (χ C : ℝ) := (χ * Real.log (2*C) + slope χ) / (χ-1)
def rate (χ C D : ℝ) := (Real.log (D+1) + offset χ C) / 2

private theorem step (hχ : 1 < χ) (C L : ℝ) (k : ℕ) :
    (Real.log (2*C) + k * Real.log χ + (L * (2*χ^k) - (k*slope χ + offset χ C))) * χ =
    L * (2*χ^(k+1)) - (((k+1 : ℕ) : ℝ)*slope χ + offset χ C) := by
  have hn := (sub_pos.mpr hχ).ne'
  have ha : slope χ * (χ-1) = χ * Real.log χ := div_mul_cancel₀ _ hn
  have hb : offset χ C * (χ-1) = χ * Real.log (2*C) + slope χ := div_mul_cancel₀ _ hn
  rw [pow_succ, Nat.cast_add, Nat.cast_one]
  linarith only [hb, congrArg (fun t => (k : ℝ)*t) ha]

/-- No measure assumptions are required for the scalar recurrence. -/
theorem iterate {M : ℝ → ℝ} (hχ : 1 < χ) (hc : 1 ≤ C)
    (hn : ∀ p, 2 ≤ p → 0 ≤ M p) (h₂ : M 2 ≤ D)
    (growth : ∀ p : ℝ, 2 ≤ p → M (p*χ)^χ⁻¹ ≤ C*p*M p) (k : ℕ) :
    M (2*χ^k) ≤ Real.exp (rate χ C D * (2*χ^k)) := by
  have hx : 0 < χ := by linarith
  have cp : 0 < C := by linarith
  have ha : 0 ≤ slope χ := div_nonneg (mul_nonneg hx.le (Real.log_nonneg hχ.le))
    (sub_nonneg.mpr hχ.le)
  have hb : 0 ≤ offset χ C := div_nonneg
    (add_nonneg (mul_nonneg hx.le (Real.log_nonneg (by linarith))) ha) (sub_nonneg.mpr hχ.le)
  have h (j : ℕ) : M (2*χ^j) ≤
      Real.exp (rate χ C D * (2*χ^j) - (j*slope χ + offset χ C)) := by
    induction j with
    | zero =>
        have hd := (hn 2 le_rfl).trans h₂
        simp only [pow_zero, Nat.cast_zero, zero_mul, zero_add, mul_one]
        rw [rate, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), add_sub_cancel_right,
          Real.exp_log (by linarith)]
        linarith
    | succ j ih =>
        have hp : 2 ≤ 2*χ^j := le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hχ.le)
        have hq := hp.trans (le_mul_of_one_le_right (by linarith) hχ.le)
        rw [← step hχ C, Real.exp_mul, Real.exp_add, Real.exp_add, Real.exp_log (by positivity),
          Real.exp_natCast_mul, Real.exp_log hx, show 2 * C * χ^j = C * (2 * χ^j) by ring]
        rw [pow_succ, ← mul_assoc]
        apply (Real.rpow_inv_le_iff_of_pos (hn _ hq) (by positivity) hx).mp
        exact (growth _ hp).trans (mul_le_mul_of_nonneg_left ih (by positivity))
  exact (h k).trans (Real.exp_le_exp.mpr (sub_le_self _ (by positivity)))

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X]
  [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
  {u : X → ℝ}

/-- Every strict superlevel set has zero volume. The open-set assumption
is needed to turn the resulting essential bound into a pointwise one. -/
theorem pointwise {L : ℝ} (cu : Continuous u) (hu : ∀ x, 0 ≤ u x) (hχ : 1 < χ)
    (h : ∀ k : ℕ, moment μ (2*χ^k) u ≤ Real.exp (L * (2*χ^k))) (x : X) :
    u x ≤ Real.exp L := by
  by_contra! hbad
  obtain ⟨b, hb, hx⟩ := exists_between hbad
  let s := {y | b < u y}
  have hs : IsOpen s := isOpen_lt continuous_const cu
  have hm : 0 < μ.real s :=
    ENNReal.toReal_pos (hs.measure_pos μ ⟨x, hx⟩).ne' (measure_ne_top μ s)
  have hbp := (Real.exp_pos _).trans hb
  have hlog : L < Real.log b := (Real.lt_log_iff_exp_lt hbp).mpr hb
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (-Real.log (μ.real s) / (2*(Real.log b - L))) hχ
  have ch : 0 < χ := by linarith
  have hp : 0 ≤ 2*χ^k := by positivity
  have hi := integrable_pow (μ := μ) cu hp
  have low := setIntegral_mono_on (integrable_const (μ := μ) (b^(2*χ^k))).integrableOn hi.integrableOn
    hs.measurableSet (fun y hy => Real.rpow_le_rpow hbp.le (le_of_lt (show b < u y from hy)) hp)
  have a := (low.trans (setIntegral_le_integral hi
    (ae_of_all _ fun y => Real.rpow_nonneg (hu y) _))).trans (h k)
  rw [setIntegral_const, smul_eq_mul, Real.rpow_def_of_pos hbp,
    ← Real.exp_log hm, ← Real.exp_add, Real.exp_le_exp] at a
  rw [div_lt_iff₀ (by linarith : 0 < 2*(Real.log b - L))] at hk
  linarith only [a, hk]

/-- A quantitative version for continuous nonnegative functions. -/
theorem bound (cu : Continuous u) (hu : ∀ x, 0 ≤ u x)
    (hχ : 1 < χ) (hc : 1 ≤ C) (h₂ : moment μ 2 u ≤ D)
    (growth : ∀ p : ℝ, 2 ≤ p → moment μ (p*χ) u ^ χ⁻¹ ≤ C*p*moment μ p u)
    (x : X) : u x ≤ Real.exp (rate χ C D) :=
  pointwise cu hu hχ (iterate (M := fun p => moment μ p u) hχ hc
    (fun _ _ => moment_nonneg _ _ hu) h₂ growth) x

end Kahler.Moser
