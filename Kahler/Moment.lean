module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Real powers and moments of nonnegative observables on a fixed slice -/

@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory Set

/-- One version of Young's inequality proved by splitting at u = A v. -/
theorem young_linear {p C c A u v : ℝ} (hp : 0 ≤ p) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hA : 0 ≤ A) (hCA : C ≤ c * A) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    C * (u ^ p * v) ≤ c * u ^ (p+1) + C * A ^ p * v ^ (p+1) := by
  rw [Real.rpow_add_one' hu (by linarith), Real.rpow_add_one' hv (by linarith)]
  rcases le_total u (A*v) with h | h
  · have h' := Real.rpow_le_rpow hu h hp
    rw [Real.mul_rpow hA hv] at h'
    apply le_add_of_nonneg_of_le (by positivity)
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h' hv) hC]
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have h' : C * v ≤ c * u := by
      calc C * v ≤ c * A * v := mul_le_mul_of_nonneg_right hCA hv
           _ = c * (A * v) := mul_assoc _ _ _
           _ ≤ _ := mul_le_mul_of_nonneg_left h hc
    linarith only [mul_le_mul_of_nonneg_left h' (Real.rpow_nonneg hu p)]

variable {X : Type*} [MeasurableSpace X]

/-- Moment of a nonnegative observable, without a root or normalization. -/
def moment (μ : Measure X) (p : ℝ) (u : X → ℝ) : ℝ := ∫ x, u x ^ p ∂μ

theorem moment_nonneg {u : X → ℝ} (μ : Measure X) (p : ℝ) (hu : ∀ x, 0 ≤ u x) :
    0 ≤ moment μ p u := integral_nonneg fun x => Real.rpow_nonneg (hu x) _

/-- Squaring a gradient before taking its moment doubles the real exponent. -/
theorem moment_sq {μ : Measure X} {p : ℝ} {g : X → ℝ} (hg : ∀ x, 0 ≤ g x) :
    moment μ p (fun x => g x ^ 2) = moment μ (2*p) g := by
  unfold moment
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    change (g x ^ 2) ^ p = g x ^ ((2 : ℝ) * p)
    rw [Real.rpow_mul (hg x), Real.rpow_two])

variable [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X]
variable {μ : Measure X} [IsFiniteMeasure μ] {u R Q : X → ℝ} {p : ℝ}

theorem integrable_pow (hc : Continuous u) (hp : 0 ≤ p) :
    Integrable (fun x => u x ^ p) μ :=
  ((Real.continuous_rpow_const hp).comp hc).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem moment_mono (hp : 0 ≤ p) (hu : Continuous u) (hr : Continuous R)
    (hn : ∀ x, 0 ≤ u x) (hle : ∀ x, u x ≤ R x) :
    moment μ p u ≤ moment μ p R :=
  integral_mono (integrable_pow hu hp) (integrable_pow hr hp)
    fun x => Real.rpow_le_rpow (hn x) (hle x) hp

/-- Change to a fixed lower exponent. No lower bound for
the volume is necessary. The high p from exists_good may depend on B. -/
theorem moment_lower {g : X → ℝ} {q : ℝ}
    (hq : 0 ≤ q) (hqp : q ≤ p) (hg : Continuous g) (hn : ∀ x, 0 ≤ g x) :
    moment μ q g ≤ μ.real univ + moment μ p g := by
  have i := integrable_pow (μ := μ) hg (hq.trans hqp)
  have hj := integral_mono (integrable_pow hg hq) ((integrable_const 1).add i)
    (fun x => show g x ^ q ≤ 1 + g x ^ p from by
      rcases le_total (g x) 1 with h | h
      · exact (Real.rpow_le_one (hn x) h hq).trans (le_add_of_nonneg_right
          (Real.rpow_nonneg (hn x) _))
      · exact (Real.rpow_le_rpow_of_exponent_le h hqp).trans
          (le_add_of_nonneg_left zero_le_one))
  simp only [Pi.add_apply] at hj
  rw [integral_add (integrable_const _) i, integral_const, smul_eq_mul, mul_one] at hj
  exact hj

end Kahler
