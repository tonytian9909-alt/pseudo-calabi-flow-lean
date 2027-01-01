module

public import PCF.Convergence.InteriorDecay
public import PCF.Convergence.ReferenceChart
public import PCF.Flow.Compact

/-! # From properness and local stability to smooth convergence

Properness and smooth convergence using the Chen–Zheng local calculation.

Obtain a regular family from the same LCMA and Cheng–Tian estimates as in
the long-time proof. The topology appearing in properness is confined to
the construction of these windows. The strong topology at the cluster
point is supplied independently by StrongInputs.
-/
@[expose] public section
namespace PCF.Flow
open Set MeasureTheory PCF.Flow.ParabolicTheory

section RateAdapters
variable {H X G : Type*} [Group G] [MulAction G H] {φ : ℝ → H} {err : Errors H}

/-- Extract precisely the finite initial bound for the smooth-data version. -/
theorem RateInputs.first_unit (rates : RateInputs G err φ) (y : H) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 1, err.total k (φ t) y ≤ B := by
  obtain ⟨B, hb, bound⟩ := rates.bounded y k 1 zero_le_one
  exact ⟨B, hb, fun t ht => bound t ht.1 ht.2⟩

/-- Reuse previously supplied static comparisons on regular states. -/
theorem RateInputs.comparison (rates : RateInputs G err φ)
    (m : Model H X) (q : Observables H X) : Comparison m q err where
  interpolate k := by
    obtain ⟨I, hi, est⟩ := rates.interpolate k
    exact ⟨I, hi, fun x _ y _ => est x y⟩
  metric k := by
    obtain ⟨K, hk, est⟩ := rates.metric_control k
    exact ⟨K, hk, fun x _ y _ => est x y⟩

end RateAdapters

variable {G V Z H X : Type*} [Group G] [MulAction G H]
  [PseudoMetricSpace H] {m : Model H X} {q : Observables H X} {err : Errors H}
  {base : H} {φ : ℝ → H}

section General
variable [PseudoMetricSpace X]

/-- A direct alternative to convergence_of_estimates. It suffices to test
dissipation on the compact regular families, since there the zero set and
the continuity of dissipation are already part of Limits.extract. -/
theorem ParabolicTheory.StrongInputs.convergence_of_estimates (a : StrongInputs G V Z m q err)
    (e : Estimates m) (ext : Continuation m) (hr : LCMA.UniformResolvent m.toFamily)
    (gauge : Gauge G m base) (p : ProperModulo G base m.mabuchi)
    (c : CriterionInputs m) (grad : q.gradF = c.norms.grad c.norms.p)
    (higher : ContinuationEstimates.Higher m.criterionEquation c.norms q.size q.ellipticity)
    (law : External.EnergyDissipation m q.diss) (nn : ∀ h, 0 ≤ q.diss h)
    (bounded : ∀ h, ∃ B, ∀ x, |m.potential h x| ≤ B)
    (sol : m.Solution φ (Ici 0)) :
    ∃ y, IsCscK m q y ∧ PositiveExponential err φ y := by
  obtain ⟨σ, hf⟩ := gauge.late_density e p sol (drop_of_dissipation law nn φ none sol)
  have sols (j : ℕ) : m.Solution (gauged σ φ j) (Ici 0) := gauge.pull _ _ sol
  have reg := (Smoothing.of_analysis c.analysis grad higher).late hr.traceEstimate sols hf
  obtain ⟨b, low⟩ := p.lower
  obtain ⟨y, hy, s, hs, rate⟩ := a.regular_windows c.cauchy law nn gauge.pull
    (gauge.invariant p.lower) bounded
    sol ⟨b, fun t _ => low (φ t)⟩ σ reg
  exact ⟨y, hy, a.positive e ext hr.traceEstimate c higher sol hy hs rate⟩

end General

namespace CompactInputs
variable [MetricSpace X] [MeasurableSpace X] [CompactSpace X] [Nonempty X] [BorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] {b : ℝ}
  (a : CompactInputs m μ b)
include a

/-- For rough data the constants for high derivatives may depend on the
positive waiting time. The exponent does not. Only the existing finite-time
energy dissipation law is used, in the same normalization as for existence. -/
theorem global_and_convergence_of_stability
    (act : ActionLaws G m) (change : ChangeInputs G m base)
    (same : ∀ h, a.energy.diss h = q.diss h)
    (grad : q.gradF = a.criterion.norms.grad a.criterion.norms.p)
    (higher : ContinuationEstimates.Higher m.criterionEquation a.criterion.norms q.size q.ellipticity)
    (strong : (∀ g : G, ∀ h, m.mabuchi (g • h) = m.mabuchi h) →
      StrongInputs G V Z m q err) (initial : H) :
    ∃ φ : ℝ → H, φ 0 = initial ∧ m.Solution φ (Ici 0) ∧
      (∀ ψ, ψ 0 = initial → m.Solution ψ (Ici 0) → EqOn φ ψ (Ici 0)) ∧
      (ProperModulo G base m.mabuchi →
        ∃ y, IsCscK m q y ∧ PositiveExponential err φ y) := by
  obtain ⟨ψ, init, sol, uniq⟩ := a.long_time initial
  refine ⟨ψ, init, sol, uniq, fun proper => ?_⟩
  let data := a.envelopes.toMomentInputs (a.geometry.of_volume μ a.mean) a.energy
  have law : External.EnergyDissipation m q.diss := by
    rw [← funext same]
    exact a.energy.dissipation
  have bounded (h : H) : ∃ B, ∀ x, |m.potential h x| ≤ B := by
    obtain ⟨B, hb⟩ := isCompact_univ.exists_bound_of_continuousOn
      (a.geometry.contPotential h).continuousOn
    exact ⟨B, fun x => by simpa only [Real.norm_eq_abs] using hb x (mem_univ x)⟩
  exact (strong (act.invariant proper.lower)).convergence_of_estimates (a.energy.toEstimates data a.waiting) a.continuation
    (LCMA.scaleResolvent_of_tested μ a.lcma).uniform (act.gauge change a.energy data) proper
    a.criterion grad higher law (fun h => (a.energy.diss_nonneg h).trans_eq (same h))
    bounded sol

/-- Smooth-data version with exactly the time range of Theorem 6.6.
It suffices to know that the initial unit of the given trajectory is
bounded in each spatial norm relative to a stationary comparison state. -/
theorem global_and_exponential_of_stability
    (act : ActionLaws G m) (change : ChangeInputs G m base)
    (same : ∀ h, a.energy.diss h = q.diss h)
    (grad : q.gradF = a.criterion.norms.grad a.criterion.norms.p)
    (higher : ContinuationEstimates.Higher m.criterionEquation a.criterion.norms q.size q.ellipticity)
    (strong : (∀ g : G, ∀ h, m.mabuchi (g • h) = m.mabuchi h) →
      StrongInputs G V Z m q err) (initial : H)
    (early : ∀ ψ, ψ 0 = initial → m.Solution ψ (Ici 0) → ∀ y, IsCscK m q y →
      ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 1, err.total k (ψ t) y ≤ B) :
    ∃ φ : ℝ → H, φ 0 = initial ∧ m.Solution φ (Ici 0) ∧
      (∀ ψ, ψ 0 = initial → m.Solution ψ (Ici 0) → EqOn φ ψ (Ici 0)) ∧
      (ProperModulo G base m.mabuchi → ∃ y, IsCscK m q y ∧ Exponential err φ y) := by
  obtain ⟨ψ, init, sol, uniq, conv⟩ :=
    a.global_and_convergence_of_stability act change same grad higher strong initial
  refine ⟨ψ, init, sol, uniq, fun proper => ?_⟩
  obtain ⟨y, hy, rate⟩ := conv proper
  exact ⟨y, hy, rate.exponential (early _ init sol _ hy)⟩

end CompactInputs
end PCF.Flow
