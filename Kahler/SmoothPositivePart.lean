module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-! # A smooth convex minorant of the positive part

Integrating a monotone transition gives supporting lines with slopes in
[0,1]. In particular the support estimate survives translation and
rescaling without changing the Hessian constant.
-/
@[expose] public section
namespace Kahler
open Set Real MeasureTheory
open scoped ContDiff

private theorem primitive_support {σ : ℝ → ℝ} (hc : Continuous σ) (hm : Monotone σ)
    (s t : ℝ) :
    (∫ x in (0:ℝ)..s, σ x) + σ s * (t-s) ≤ ∫ x in (0:ℝ)..t, σ x := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 s) (hc.intervalIntegrable s t)]
  apply add_le_add_right
  rcases le_total s t with h | h
  · have bound := intervalIntegral.integral_mono_on (μ := volume) h
      (intervalIntegrable_const (c := σ s)) (hc.intervalIntegrable s t)
      (fun _ hx => hm hx.1)
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at bound
  · have bound := intervalIntegral.integral_mono_on (μ := volume) h
      (hc.intervalIntegrable t s) (intervalIntegrable_const (c := σ s))
      (fun _ hx => hm hx.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at bound
    rw [intervalIntegral.integral_symm]
    linarith only [bound]

/-- A smooth approximation from below to the positive part, with error
at most one and a supporting affine function at every point. -/
theorem smooth_positive_part :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ s, s ≤ 0 → θ s = 0) ∧
      (∀ s, 0 ≤ θ s ∧ θ s ≤ max s 0 ∧ s-1 ≤ θ s) ∧
      ∀ s : ℝ, ∃ c : ℝ, c ∈ Icc (0:ℝ) 1 ∧ ∀ t : ℝ, θ s + c*(t-s) ≤ θ t := by
  let θ (s : ℝ) := ∫ t in (0:ℝ)..s, smoothTransition t
  have hc := smoothTransition.continuous
  have slope (s : ℝ) : HasDerivAt θ (smoothTransition s) s :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have support (s t : ℝ) : θ s + smoothTransition s * (t-s) ≤ θ t :=
    primitive_support hc smoothTransition.monotone s t
  have zero (s : ℝ) (hs : s ≤ 0) : θ s = 0 := by
    have eq : EqOn smoothTransition (fun _ => (0:ℝ)) (uIcc 0 s) := by
      rw [uIcc_of_ge hs]
      exact fun _ ht => smoothTransition.zero_of_nonpos ht.2
    exact (intervalIntegral.integral_congr eq).trans intervalIntegral.integral_zero
  have nn (s : ℝ) : 0 ≤ θ s := by
    simpa only [zero 0 le_rfl, smoothTransition.zero_of_nonpos le_rfl, zero_mul, add_zero]
      using support 0 s
  refine ⟨θ,?_,zero,fun s => ⟨nn s,?_,?_⟩,
    fun s => ⟨smoothTransition s,⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩,support s⟩⟩
  · rw [contDiff_infty_iff_deriv, show deriv θ = smoothTransition from funext fun s => (slope s).deriv]
    exact ⟨fun s => (slope s).differentiableAt,smoothTransition.contDiff⟩
  · rcases le_total s 0 with h | h
    · exact (zero s h).trans_le (le_max_right _ _)
    refine le_trans ?_ (le_max_left s 0)
    linarith only [support s 0, zero 0 le_rfl, mul_le_of_le_one_left h (smoothTransition.le_one s)]
  · have line := support 1 s
    rw [smoothTransition.one_of_one_le le_rfl, one_mul] at line
    exact (le_add_of_nonneg_left (nn 1)).trans line

end Kahler
