module

public import PCF.W1pEstimate.Evolution.PressureSlice
public import PCF.W1pEstimate.Static.Pointwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Inverse trace in (4.170) and transfer of Lemma 4.11 to the moving volume -/

@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Pressure
open MeasureTheory

export PCF.ContinuationEstimates.Static (inverse_trace)

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [CompactSpace X] [BorelSpace X]
variable {B p n γ M V L t H : ℝ} {U : X → ℝ}

/-- Integral consequence of (4.170), retaining the total mass. Here U is
n+Δ₀φ, and q = n (p+1) is precisely the exponent required in Lemma 4.11. -/
theorem Slice.trace_moment (a : Slice X) (hp : 0 ≤ p) (hn : 0 ≤ n) (hm : 0 ≤ M)
    (hu : Continuous U) (h₀ : ∀ x, 0 ≤ U x)
    (h : ∀ x, a.R x ≤ M * (U x ^ n + 1)) :
    moment a.μ (p+1) a.R ≤ (2*M) ^ (p+1) *
      (moment a.μ (n*(p+1)) U + a.μ.real Set.univ) := by
  have hq : 0 ≤ p+1 := by positivity
  have i₁ := integrable_pow (μ := a.μ) a.contR hq
  have i₂ := integrable_pow (μ := a.μ) hu (mul_nonneg hn hq)
  have hb (x : X) : a.R x ^ (p+1) ≤ (2*M)^(p+1) * (U x ^ (n*(p+1)) + 1) := by
    rw [Real.rpow_mul (h₀ x)]
    have h' := Real.rpow_nonneg (h₀ x) n
    rcases le_total (U x ^ n) 1 with he | he
    · have ha : a.R x ≤ 2*M := by linarith only [h x, mul_le_mul_of_nonneg_left he hm]
      apply (Real.rpow_le_rpow (a.r_nonneg x) ha hq).trans
      exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (by positivity))
    · have ha : a.R x ≤ 2*M * U x ^ n := by
        linarith only [h x, mul_le_mul_of_nonneg_left he hm]
      apply (Real.rpow_le_rpow (a.r_nonneg x) ha hq).trans
      rw [Real.mul_rpow (by positivity) h']
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
  have hi := integral_mono i₁ ((i₂.add (integrable_const 1)).const_mul ((2*M)^(p+1))) hb
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul, integral_add i₂ (integrable_const _), integral_const,
    smul_eq_mul, mul_one] at hi
  exact hi

/-- Passing from ω₀ⁿ to ω_φⁿ costs exp B, at the *same* moment order. -/
theorem Slice.volume_comparison (a : Slice X) {ν : Measure X} [IsFiniteMeasure ν]
    (hp : 0 ≤ p) (hu : Continuous U) (h₀ : ∀ x, 0 ≤ U x) (hf : ∀ x, |a.F x| ≤ B)
    (hvol : ∀ f : X → ℝ, Continuous f → (∫ x, f x ∂a.μ) = ∫ x, Real.exp (a.F x) * f x ∂ν) :
    moment a.μ p U ≤ Real.exp B * moment ν p U := by
  have hi : Continuous (fun x => U x ^ p) := (Real.continuous_rpow_const hp).comp hu
  unfold moment
  rw [hvol _ hi, ← integral_const_mul]
  exact integral_mono ((a.contF.rexp.mul hi).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) ((integrable_pow hu hp).const_mul _)
    fun x => mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr ((le_abs_self _).trans (hf x))) (Real.rpow_nonneg (h₀ x) _)

/-- (4.170)–(4.171) using Lemma 4.11 in its original background measure ν.
Take t to be elapsed time, γ = exponent n p, M = 1 + n exp B. -/
theorem Slice.weighted_trace (a : Slice X) {ν : Measure X} [IsFiniteMeasure ν]
    (hp : 0 ≤ p) (hn : 0 ≤ n) (hm : 0 ≤ M) (hγ : 0 ≤ γ)
    (ht : 0 ≤ t) (hl : t ≤ L) (hv : a.μ.real Set.univ ≤ V)
    (hu : Continuous U) (h₀ : ∀ x, 0 ≤ U x) (hf : ∀ x, |a.F x| ≤ B)
    (hvol : ∀ f : X → ℝ, Continuous f → (∫ x, f x ∂a.μ) = ∫ x, Real.exp (a.F x) * f x ∂ν)
    (h : ∀ x, a.R x ≤ M * (U x ^ n + 1))
    (hb : t ^ γ * moment ν (n*(p+1)) U ≤ H) :
    t ^ γ * moment a.μ (p+1) a.R ≤ (2*M) ^ (p+1) * (Real.exp B * H + L ^ γ * V) := by
  have ht' := Real.rpow_nonneg ht γ
  have hf' := a.volume_comparison (by positivity : 0 ≤ n*(p+1)) hu h₀ hf hvol
  apply (mul_le_mul_of_nonneg_left (a.trace_moment hp hn hm hu h₀ h) ht').trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by positivity) _)
  rw [mul_add]
  refine add_le_add ?_ (mul_le_mul (Real.rpow_le_rpow ht hl hγ) hv
    measureReal_nonneg (Real.rpow_nonneg (ht.trans hl) _))
  linarith only [mul_le_mul_of_nonneg_left hf' ht', mul_le_mul_of_nonneg_left hb (Real.exp_pos B).le]

end PCF.ContinuationEstimates.Pressure
