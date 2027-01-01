module

public import Kahler.TraceIdentities
import Kahler.LinearizedGreen
import Mathlib.Tactic.NormNum

/-! # Green symmetry for a continuous metric and its measure

Each test pairing depends continuously on the coefficients and the log
density. This passes formal symmetry to limits without differentiating
the limiting metric.
-/
@[expose] public section
namespace Kahler.ComplexCover.Form
open MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  [MeasurableSpace X] {a : ComplexCover ι κ X}

/-- Symmetry on fourth-order real tests, with the complex trace convention. -/
def TraceSymmetry (G : a.Form) (μ : Measure X) : Prop :=
  ∀ z w : a.Test4, (∫ x, z.val x * G.traceTest w x ∂μ) =
    ∫ x, G.traceTest z x * w.val x ∂μ

variable [CompactSpace X] [BorelSpace X]

theorem traceSymmetry_of_metric [Fintype κ] {G : a.Form}
    (g : a.Potential) (p : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (eq : ∀ i y, y ∈ (a.e i).source → G.coeff i y = g.metric i y) :
    G.TraceSymmetry (g.volume ν) := by
  intro z w
  simp_rw [traceTest_of_coeff_eq eq, mul_comm (g.laplacian z.val _) (w.val _)]
  exact g.integral_laplacian_symm (fun i => (w.property i).of_le (by norm_num))
    (fun i => (z.property i).of_le (by norm_num)) p ν

theorem Joint.isClosed_traceSymmetry {A : Type*} [TopologicalSpace A]
    {μ : Measure X} [IsFiniteMeasure μ] {G : A → a.Form} {r : A → X → ℝ}
    (hg : Joint G) (hp : ∀ t, (G t).Positive)
    (hr : Continuous (fun y : A × X => r y.1 y.2)) :
    IsClosed {t | (G t).TraceSymmetry (weightMeasure μ (fun x => Real.exp (r t x)))} := by
  simp only [TraceSymmetry, Set.ofPred_forall]
  refine isClosed_iInter fun z => isClosed_iInter fun w => ?_
  have c (v : a.Test4) : Continuous (fun y : A × X => v.val y.2) :=
    (a.continuous_test (v := v.val) fun i => (v.property i).of_le (by norm_num)).comp
      continuous_snd
  have tr (v : a.Test4) := hg.pair hp hg (Joint.const (testHess v))
  exact isClosed_eq
    (continuous_integral_weight (μ := μ) hr (f := fun t x => z.val x * (G t).traceTest w x)
      ((c z).mul (tr w)))
    (continuous_integral_weight (μ := μ) hr (f := fun t x => (G t).traceTest z x * w.val x)
      ((tr z).mul (c w)))

end Kahler.ComplexCover.Form
