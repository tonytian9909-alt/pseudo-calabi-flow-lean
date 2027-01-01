module

public import Kahler.Pluripotential.ContactExponential

/-! # Logarithmic energy bounds for a background of mass one -/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [MetricSpace M]
  [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M]
  {a : ComplexCover ι κ M} {b : a.Potential}
  {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]

/-- The same background volume is used for both
the α-invariant and the exponential integral. -/
theorem AffineMA.log_exponential (solve : b.AffineMA)
    (hn : 0 < Fintype.card ι) (unit : (b.volume ν).real univ = 1)
    (alpha : AlphaInvariant (fun f => ∫ x, f x ∂b.volume ν) b.ContinuousPSH) (d : ℝ) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ k : ℝ, 1 ≤ k → ∀ u, b.ContinuousPSH u →
      ∀ δ : ℝ, 0 < δ → (∀ x, u x ≤ -δ) →
      Real.log (∫ x, Real.exp (-(k*d) * u x) ∂b.volume ν) ≤
        A * k^(1 + Fintype.card ι) * (∫ x, -u x ∂a.mongeAmpere ν b.metric u) + B := by
  let : IsProbabilityMeasure (b.volume ν) := ⟨(ENNReal.toReal_eq_one_iff _).mp unit⟩
  obtain ⟨A,B,hA,hB,est⟩ := solve.exponential (ν := ν) hn unit alpha d
  refine ⟨A,B,hA,hB,fun k hk u hu δ hδ top => ?_⟩
  have cont : Continuous (fun x => Real.exp (-(k*d) * u x)) :=
    (continuous_const.mul hu.continuous).rexp
  have pos := integral_exp_pos (μ := b.volume ν)
    (cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  exact (Real.log_le_iff_le_exp pos).mpr (est k hk u hu δ hδ top)

/-- The energy-one inequality used by the PCF envelope argument.
The normalization of the input has a gap of one below zero. -/
theorem AffineMA.unitEnergy (solve : b.AffineMA)
    (hn : 0 < Fintype.card ι)
    (alpha : AlphaInvariant (fun f => ∫ x, f x ∂b.volume ν) b.ContinuousPSH) :
    b.UnitEnergy ν := by
  intro mass
  have unit : (b.volume ν).real univ = 1 := by
    simpa only [integral_const, smul_eq_mul, mul_one] using mass
  obtain ⟨A,B,hA,hB,est⟩ := solve.log_exponential hn unit alpha 1
  refine ⟨A,B,hA,hB,fun k hk u hu _ top => ?_⟩
  simpa only [mul_one] using est k (by exact_mod_cast hk) u hu 1 zero_lt_one
    (fun x => top.2 (mem_range_self x))

end Kahler.ComplexCover.Potential
