module

public import Kahler.FormHessianBound
public import Kahler.Density
public import Kahler.WeightedProbability
import Kahler.WeightedFunctional
import Mathlib.Tactic.NormNum

/-! # Persistence of two integral identities under continuous changes of metric

Only the test is differentiated. The measure varies by a continuous
log density. Each test gives a closed condition on the parameter, so
there is no choice of tests or exchange of suprema in the limit.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory

variable {M A : Type*} [TopologicalSpace M] [MeasurableSpace M]
  [TopologicalSpace A] {μ : Measure M}

/-- A parameter-dependent integral with a continuous log density. -/
theorem continuous_integral_weight [CompactSpace M] [BorelSpace M] [IsFiniteMeasure μ]
    {r f : A → M → ℝ} (hr : Continuous (fun y : A × M => r y.1 y.2))
    (hf : Continuous (fun y : A × M => f y.1 y.2)) :
    Continuous (fun t => ∫ x, f t x ∂weightMeasure μ (fun x => Real.exp (r t x))) := by
  let R : C(A × M,ℝ) := ⟨_,hr⟩
  let Z : C(A × M,ℝ) := ⟨_,hf⟩
  have h := ((WeightedAverage.functional_smooth μ).continuous.comp R.curry.continuous).clm_apply
    Z.curry.continuous
  refine h.congr fun t => ?_
  rw [Function.comp_apply, WeightedAverage.functional_apply, weightMeasure,
    integral_exp_density (show Continuous (r t) from (R.curry t).continuous)]
  rfl

namespace ComplexCover.Form
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {a : ComplexCover ι κ M}

/-- The zero trace integral and the complex Hessian square identity. -/
def TraceIdentities (G : a.Form) (μ : Measure M) : Prop :=
  ∀ z : a.Test4, (∫ x, G.traceTest z x ∂μ) = 0 ∧
    (∫ x, G.pair (testHess z) (testHess z) x ∂μ) = ∫ x, G.traceTest z x ^ 2 ∂μ

theorem TraceIdentities.two {G : a.Form} (h : G.TraceIdentities μ) (hp : G.Positive) :
    G.HessianBound μ 2 1 :=
  hp.bound_two fun z => (h z).2

omit [MeasurableSpace M] in
/-- Agreement on the chart sources suffices to compute the trace.
No equality of coefficient extensions outside these sources is needed. -/
theorem traceTest_of_coeff_eq {G : a.Form} {g : a.Potential}
    (eq : ∀ i y, y ∈ (a.e i).source → G.coeff i y = g.metric i y)
    (z : a.Test4) (x : M) : G.traceTest z x = g.laplacian z.val x := by
  rw [← traceTest_metric, traceTest, traceTest, pair, pair, eq _ _ (a.point_mem x)]
  rfl

variable [CompactSpace M] [BorelSpace M]

theorem traceIdentities_of_metric [Fintype κ] {G : a.Form}
    (g : a.Potential) (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (eq : ∀ i y, y ∈ (a.e i).source → G.coeff i y = g.metric i y) :
    G.TraceIdentities (g.volume ν) := by
  intro z
  have e (D E : a.Form) (x : M) : G.pair D E x = D.contraction E g x := by
    rw [pair, eq _ _ (a.point_mem x)]
    rfl
  simp_rw [traceTest_of_coeff_eq eq, e]
  exact ⟨g.integral_laplacian w ν (f := z.val) (fun i => (z.property i).of_le (by norm_num)),
    g.integral_hessian_sq w ν z.property⟩

variable [IsFiniteMeasure μ] {G : A → a.Form} {r : A → M → ℝ}
  (hg : Joint G) (hp : ∀ t, (G t).Positive)
  (hr : Continuous (fun y : A × M => r y.1 y.2))

include hg hp hr

theorem Joint.isClosed_traceIdentities :
    IsClosed {t | (G t).TraceIdentities (weightMeasure μ (fun x => Real.exp (r t x)))} := by
  simp only [TraceIdentities, Set.ofPred_forall]
  apply isClosed_iInter
  intro z
  let D := testHess z
  have tr := hg.pair hp hg (Joint.const D)
  have sq := hg.pair hp (Joint.const D) (Joint.const D)
  have c := continuous_integral_weight (μ := μ) hr (f := fun t => (G t).traceTest z) tr
  have l := continuous_integral_weight (μ := μ) hr (f := fun t => (G t).pair D D) sq
  have h := continuous_integral_weight (μ := μ) hr
    (f := fun t x => (G t).traceTest z x ^ 2) (tr.pow 2)
  exact (isClosed_eq c continuous_const).inter (isClosed_eq l h)

/-- Uniform constants survive approximation at all nonnegative powers. -/
theorem Joint.isClosed_hessianBound {q : ℝ} (hq : 0 ≤ q) (H : ℝ) :
    IsClosed {t | (G t).HessianBound (weightMeasure μ (fun x => Real.exp (r t x))) q H} := by
  simp only [HessianBound, Set.ofPred_forall]
  apply isClosed_iInter
  intro z
  let D := testHess z
  have tr := hg.pair hp hg (Joint.const D)
  have sq := hg.pair hp (Joint.const D) (Joint.const D)
  have l := continuous_integral_weight (μ := μ) hr
    (f := fun t x => Real.sqrt ((G t).pair D D x) ^ q)
    (sq.sqrt.rpow_const (fun _ => Or.inr hq))
  have h := continuous_integral_weight (μ := μ) hr
    (f := fun t x => |(G t).traceTest z x| ^ q) (tr.abs.rpow_const (fun _ => Or.inr hq))
  exact isClosed_le l (continuous_const.mul h)

end ComplexCover.Form
end Kahler
