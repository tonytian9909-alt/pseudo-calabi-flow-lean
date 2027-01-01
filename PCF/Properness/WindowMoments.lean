module

public import PCF.C0Estimate.CoverDensityMoments
public import PCF.Properness.CoverAction
public import PCF.Stability.EquilibriumRestart

/-! # A single sequence of gauges for all density moments

Tian–Zheng, Proposition 6.7. Properness selects the group elements
before the moment exponent is supplied. The energy comparison and the
bound for the Jacobian use the same background constants as Theorem 6.2.
-/
@[expose] public section
namespace PCF.Flow.CoverModel
open Kahler MeasureTheory Set

variable {H X κ E F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [haar : ν.IsAddHaarMeasure]
  {G : Type*} [Group G] [MulAction G H] [PseudoMetricSpace H] {base : H}
  {A : PCF.ParabolicTheory.Operator E F} {c : CoverModel H a ν A}

/-- The trajectory is given on the nonnegative half-line. Neither
smoothing on the windows nor any asymptotic conclusion is needed. -/
theorem ContactEstimates.window_moments (e : c.ContactEstimates)
    (normal : c.charts.Normalized ν (haar := haar)) (endpoints : c.charts.ThroughBoundary)
    (act : c.Action G base)
    (proper : ProperModulo G base c.model.mabuchi)
    {φ : ℝ → H} (sol : c.model.Solution φ (Ici 0)) :
    ∃ σ : ℕ → G, σ 0 = 1 ∧ ∀ p : ℝ, 1 < p → ∃ B : ℝ, 0 < B ∧
      ∀ j : ℕ, ∀ t ∈ Icc (j : ℝ) (j + 2 : ℝ), c.model.momentAt p (gauged σ φ j t) ≤ B := by
  let g := c.energyInputs normal endpoints (mabuchi_of_normalized normal)
  have drop := ParabolicTheory.drop_of_dissipation g.dissipation g.diss_nonneg φ none sol
  obtain ⟨R,σ,first,bound⟩ := proper.gauges_of_antitoneOn φ drop
  refine ⟨σ,first,fun p order => ?_⟩
  let data := (c.geometryAt normal endpoints order).of_volume _ c.mean
  let a := (e.envelopeInputs normal data).toMomentInputs data g
  let change := act.change normal c.size.lowerA c.size.upperA c.invariant
  exact ((act.laws normal).gauge change g a).window_moments proper sol drop R σ bound
    (g.momentEstimates a)

end PCF.Flow.CoverModel
