module

public import Kahler.CenteredL2Tests
public import Kahler.TraceIdentities

/-! # Two analytic properties of the complex trace on spatial tests

Keeping density and the inverse estimate separate allows the latter
to be uniform over a family without requiring a uniform approximation
of all sources. The trace is unbundled here, so the definitions do
not require a choice of a positivity witness.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Form
open MeasureTheory Filter
open scoped Topology ENNReal

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X] [MeasurableSpace X]
  {a : ComplexCover ι κ X} (G : a.Form) (μ : Measure X)

/-- Control modulo constants, in the probability normalization. -/
def TracePoincare (A : ℝ) : Prop :=
  ∀ z : a.Test4, Real.sqrt (∫ x, (z.val x - ∫ y, z.val y ∂μ)^2 ∂μ) ≤
    A * Real.sqrt (∫ x, (G.traceTest z x)^2 ∂μ)

/-- Every centered source is an Lᵖ limit of traces of fourth-order tests. -/
def DenseTraceAt (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  ∀ η : Lp ℝ p μ, (∫ x, η x ∂μ) = 0 → ∃ z : ℕ → a.Test4, ∃ f : ℕ → Lp ℝ p μ,
    (∀ j, ⇑(f j) =ᵐ[μ] G.traceTest (z j)) ∧ Tendsto f atTop (𝓝 η)

abbrev DenseTrace := G.DenseTraceAt μ 2

end Kahler.ComplexCover.Form
