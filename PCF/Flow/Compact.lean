module

public import PCF.Flow.Inputs
public import PCF.CkAlphaEstimate.Interior
public import PCF.CkAlphaEstimate.Regularity
public import PCF.Equation.Volume
public import LCMA.Testing

/-! # Both theorems over one compact metric probability background

The same volume is used to normalize weak solutions, to test the
resolvent, and to integrate all the flow functionals.
`CoverModel.Estimates.inputs` constructs these data on a Kähler cover.
`CoverModel.Analysis.assembled` supplies the energy identities.
-/

@[expose] public section
namespace PCF.Flow
open Set MeasureTheory

variable {H X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- Common hypotheses for the compact case. None concern automorphisms. -/
structure CompactInputs (m : Model H X) (μ : Measure X) (b : ℝ) where
  mean : ∀ f : X → ℝ, m.mean f = ∫ x, f x ∂μ
  lcma : LCMA.ResolventFamily m.toFamily (LCMA.Tested μ)
  criterion : CriterionInputs m
  energy : EnergyInputs m b
  geometry : MomentGeometry m b
  envelopes : EnvelopeInputs m b
  waiting : Waiting m
  continuous : ∀ φ I, m.Solution φ I → ∀ s u, Icc s u ⊆ I →
    ContinuousOn (fun p : ℝ × X => m.F (φ p.1) p.2) (Icc s u ×ˢ univ)

namespace CompactInputs
variable {m : Model H X} {μ : Measure X} {b : ℝ}
variable [CompactSpace X] (a : CompactInputs m μ b)

include a

theorem shortTime : LocalInputs m := a.criterion.localInputs a.geometry.contF

theorem continuation : Continuation m where
  initialBound φ T ht sol := Model.initial_bound
    (a.continuous φ _ sol 0 (T/2) (fun _ h => ⟨h.1, h.2.trans_lt (half_lt_self ht)⟩))
  extensionCriterion := a.criterion.extend

variable [Nonempty X] [BorelSpace X] [IsProbabilityMeasure μ]

/-- The correction from (6.2) to CT (1.4) is uniformly bounded on any
fixed-length window, including the windows used for convergence. -/
theorem normalization {φ : ℝ → H} {s T B : ℝ} (sol : m.Solution φ (Ico s T))
    (hb : 0 ≤ B) (hf : ∀ t ∈ Ico s T, ∀ x, |m.F (φ t) x| ≤ B) :
    ∃ c : ℝ → ℝ, c s = 0 ∧ ∀ t ∈ Ico s T,
      0 ≤ c t ∧ c t ≤ B * (T - s) ∧
      HasDerivWithinAt c (m.entropy (φ t)) (Ico s T) t ∧
      ∀ x, HasDerivWithinAt (fun r => m.potential (φ r) x + c r)
        (m.F (φ t) x + m.P (φ t) x) (Ico s T) t := by
  let data := a.geometry.of_volume μ a.mean
  have one : m.mean (fun _ => 1) = 1 := by rw [a.mean]; simp
  refine data.criterion_window one sol ?_ hb hf
  intro u hu
  exact data.entropy_continuousOn one (a.continuous φ _ sol s u
    (fun _ h => ⟨h.1, h.2.trans_lt hu.2⟩))

variable [Measure.IsOpenPosMeasure μ]

/-- Starting with the initial compact window, obtain the finite-time
estimates and an extension with the given solution as its restriction. -/
theorem finite {q : Observables H X}
    (higher : ContinuationEstimates.Higher m.criterionEquation a.criterion.norms q.size q.ellipticity)
    {φ : ℝ → H} {T : ℝ} (ht : 0 < T) (sol : m.Solution φ (Ico 0 T)) :
    a.criterion.FiniteBounds q φ T :=
  let data := a.envelopes.toMomentInputs (a.geometry.of_volume μ a.mean) a.energy
  a.criterion.finite (a.energy.toEstimates data a.waiting)
    (LCMA.scaleResolvent_of_tested μ a.lcma).uniform.traceEstimate higher ht sol
    (a.continuation.initialBound _ _ ht sol)

/-- Conditional Theorem 6.5 from a tested equation and a compact background. -/
theorem long_time (initial : H) :
    ∃ φ : ℝ → H, φ 0 = initial ∧ m.Solution φ (Ici 0) ∧
      ∀ ψ, ψ 0 = initial → m.Solution ψ (Ici 0) → EqOn φ ψ (Ici 0) :=
  long_time_of_inputs a.shortTime a.continuation a.energy (a.geometry.of_volume μ a.mean)
    a.envelopes a.waiting (LCMA.scaleResolvent_of_tested μ a.lcma) initial

variable [PseudoMetricSpace H] {G : Type*} [Group G] [MulAction G H]
variable {q : Observables H X} {err : Errors H} {base : H}

/-- Conditional Theorem 6.6, with a single decay exponent for all orders. -/
theorem global_and_convergence
    (act : ActionLaws G m) (change : ChangeInputs G m base)
    (same : ∀ h, a.energy.diss h = q.diss h)
    (test : ∀ h, q.calabi h ^ 2 ≤ q.gradR h * q.diss h)
    (cov : Covariant G m q)
    (grad : q.gradF = a.criterion.norms.grad a.criterion.norms.p)
    (higher : ContinuationEstimates.Higher m.criterionEquation a.criterion.norms q.size q.ellipticity)
    (compact : Compactness m q)
    (stab : MetricStability m q err) (recover : PotentialRecovery err)
    (rates : ∀ ψ, m.Solution ψ (Ici 0) → RateInputs G err ψ) (initial : H) :
    ∃ φ : ℝ → H, φ 0 = initial ∧ m.Solution φ (Ici 0) ∧
      (∀ ψ, ψ 0 = initial → m.Solution ψ (Ici 0) → EqOn φ ψ (Ici 0)) ∧
      (ProperModulo G base m.mabuchi → ∃ y, IsCscK m q y ∧ Exponential err φ y) :=
  global_and_convergence_of_inputs a.shortTime a.continuation a.energy
    (a.geometry.of_volume μ a.mean) a.envelopes a.waiting
    (LCMA.scaleResolvent_of_tested μ a.lcma) act change same test cov
    (Smoothing.of_analysis a.criterion.analysis grad higher) compact (stab.normalized recover) rates initial

end CompactInputs
end PCF.Flow
