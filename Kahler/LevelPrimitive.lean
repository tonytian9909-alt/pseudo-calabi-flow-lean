module

public import Kahler.CoverLevel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NormNum

/-! # A primitive for one-sided energy tests

The derivative of the primitive is a smooth nondecreasing test.
The primitive vanishes on the nonpositive half-line and its quadratic
upper bound permits comparison with an L² initial error.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set MeasureTheory

theorem level_primitive {l : ℝ} (hl : 0 < l) :
    ∃ f F : ℝ → ℝ, ContDiff ℝ 2 f ∧ (∀ s, deriv f s ∈ Icc (0 : ℝ) 1) ∧
      (∀ s, 0 ≤ f s) ∧ (∀ s, HasDerivAt F (f s) s) ∧ (∀ s, 0 ≤ F s) ∧
      (∀ s b : ℝ, s ≤ b → F s ≤ b ^ 2) ∧ 0 < F l := by
  obtain ⟨f, reg, slope, zero, nn, high⟩ := level_profile (half_pos hl)
  let F (s : ℝ) := ∫ t in (0 : ℝ)..s, f t
  have vanish (s : ℝ) (hs : s ≤ 0) : F s = 0 := by
    have eq : EqOn f (fun _ => (0 : ℝ)) (uIcc 0 s) := by
      rw [uIcc_of_ge hs]
      exact fun t ht => zero t ht.2
    exact (intervalIntegral.integral_congr eq).trans intervalIntegral.integral_zero
  have df := reg.differentiable (by norm_num)
  have mono : Monotone (fun s => s - f s) := by
    apply monotone_of_deriv_nonneg (differentiable_id.sub df)
    intro s
    rw [((hasDerivAt_id s).sub (df s).hasDerivAt).deriv]
    exact sub_nonneg.mpr (slope s).2
  have le (s : ℝ) (hs : 0 ≤ s) : f s ≤ s := by
    simpa only [zero 0 le_rfl, sub_self, sub_nonneg] using mono hs
  have c := reg.continuous
  refine ⟨f, F, reg, slope, nn, ?_, ?_, ?_, ?_⟩
  · exact fun s => intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 s)
      (c.stronglyMeasurableAtFilter _ _) c.continuousAt
  · intro s
    rcases le_total s 0 with hs | hs
    · exact (vanish s hs).ge
    exact intervalIntegral.integral_nonneg hs (fun t _ => nn t)
  · intro s b h
    rcases le_total s 0 with hs | hs
    · exact (vanish s hs).trans_le (sq_nonneg b)
    have bound := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hs
      (c.intervalIntegrable 0 s) (intervalIntegrable_const (c := s))
      (fun t ht => (le t ht.1).trans ht.2)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← sq] at bound
    exact bound.trans (pow_le_pow_left₀ hs h 2)
  · exact intervalIntegral.integral_pos hl c.continuousOn (fun t _ => nn t)
      ⟨l, right_mem_Icc.mpr hl.le, (half_pos (sub_pos.mpr (half_pos hl))).trans_le
        (high l (half_le_self hl.le))⟩

end Kahler.ComplexCover.Potential
