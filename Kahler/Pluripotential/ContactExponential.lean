module

public import Kahler.Pluripotential.EnvelopeHeight
public import Kahler.ExponentialEnergyLimit
public import Kahler.Pluripotential.ContactAmplification
import Mathlib.Tactic.Linarith

/-! # Exponential energy from contact measures

The integration measure for the exponential may differ from the
background volume. Its only role is the α-invariant. The moving
Monge–Ampère energy uses the same units as the contact formula.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set

namespace Contact

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] {u w : X → ℝ} {ε q r s C E : ℝ}

/-- Compare the exponential of an obstacle with one normalized test.
The shift is charged once, outside the integral. -/
theorem exp_le_of_height (cu : Continuous u) (cw : Continuous w)
    (neg : ∀ x, u x ≤ 0) (below : ∀ x, w x ≤ r * u x)
    (hε : 0 < ε) (hq : q ≤ ε * r) (hC : 0 < C) (height : -s ≤ E)
    (bound : (∫ x, Real.exp (-ε * (w x - s)) ∂μ) ≤ C) :
    (∫ x, Real.exp (-q * u x) ∂μ) ≤ Real.exp (ε * E + Real.log C) := by
  rw [Real.exp_add,Real.exp_log hC]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left bound (Real.exp_pos _).le)
  rw [← integral_const_mul]
  apply integral_mono
  · exact (show Continuous (fun x => Real.exp (-q * u x)) from
      (continuous_const.mul cu).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact (show Continuous (fun x => Real.exp (ε * E) * Real.exp (-ε * (w x - s))) from
      continuous_const.mul (continuous_const.mul (cw.sub continuous_const)).rexp).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  intro x
  simp only [← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonpos_right hq (neg x),
    mul_le_mul_of_nonneg_left (below x) hε.le, mul_le_mul_of_nonneg_left height hε.le]

end Contact

namespace ComplexCover.Potential
variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [MetricSpace M]
  [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M]
  {a : ComplexCover ι κ M} {b v : a.Potential} {u : M → ℝ}
  {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure] {μ : Measure M} [IsFiniteMeasure μ]

/-- The real amplification r need not be an integer. -/
theorem Represents.exponential_of_contact (rep : b.Represents v u)
    (hn : 0 < Fintype.card ι) (solve : b.AffineMA)
    (unit : (b.volume ν).real univ = 1) (neg : ∀ x, u x ≤ 0)
    {ε C q r : ℝ} (hε : 0 < ε) (hC : 0 < C)
    (alpha : ∀ z, b.ContinuousPSH z → Continuous z → IsGreatest (range z) 0 →
      (∫ x, Real.exp (-ε * z x) ∂μ) ≤ C) (hr : 1 ≤ r) (hq : q ≤ ε * r) :
    (∫ x, Real.exp (-q * u x) ∂μ) ≤
      Real.exp (ε * r^(1 + Fintype.card ι) * (∫ x, -u x ∂v.volume ν) + Real.log C) := by
  have cu := rep.continuousPSH.continuous
  have cf : Continuous (fun x => r * u x) := continuous_const.mul cu
  obtain ⟨env,le⟩ := (solve.envelope_greatest cf).1
  obtain ⟨s,top⟩ := sup_normalization env.continuous
  have height := rep.envelope_height solve unit neg (zero_le_one.trans hr)
    (rep.amplified_volume hn solve hr) top
  have test : b.ContinuousPSH (fun x => b.envelope (fun y => r * u y) x - s) :=
    continuousPSH_iff.mpr ⟨env.continuous.sub continuous_const,env.upperTest.sub_const _⟩
  rw [mul_assoc]
  exact Contact.exp_le_of_height cu env.continuous neg le hε hq hC height
    (alpha _ test test.continuous top)

/-- The constants are chosen before the real order k, the potential,
and its distance below zero. The factor d converts scalar units. -/
theorem AffineMA.exponential (solve : b.AffineMA)
    (hn : 0 < Fintype.card ι) (unit : (b.volume ν).real univ = 1)
    (alpha : AlphaInvariant (fun f => ∫ x, f x ∂μ) b.ContinuousPSH) (d : ℝ) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ k : ℝ, 1 ≤ k → ∀ u, b.ContinuousPSH u →
      ∀ δ : ℝ, 0 < δ → (∀ x, u x ≤ -δ) →
      (∫ x, Real.exp (-(k*d) * u x) ∂μ) ≤
        Real.exp (A * k^(1 + Fintype.card ι) * (∫ x, -u x ∂a.mongeAmpere ν b.metric u) + B) := by
  obtain ⟨ε,C,hε,hC,est⟩ := alpha
  let t := max 1 (d/ε)
  have ht : 1 ≤ t := le_max_left _ _
  have hd' : d ≤ t * ε := (div_le_iff₀ hε).mp (le_max_right _ _)
  refine ⟨ε * t^(1 + Fintype.card ι),max 1 (Real.log C),
    mul_pos hε (pow_pos (zero_lt_one.trans_le ht) _),
    zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro k hk u hu δ hδ upper
  have hr : 1 ≤ t * k := one_le_mul_of_one_le_of_one_le ht hk
  have hq : k * d ≤ ε * (t * k) := by
    linarith only [mul_le_mul_of_nonneg_left hd' (zero_le_one.trans hk)]
  refine solve.exponential_limit (ν := ν) ?_ hu hδ upper
  intro v f rep neg
  have h := rep.exponential_of_contact hn solve unit neg hε hC est hr hq
  rw [mul_pow, ← mul_assoc] at h
  exact h.trans (Real.exp_le_exp.mpr (add_le_add le_rfl (le_max_right _ _)))

end ComplexCover.Potential
end Kahler
