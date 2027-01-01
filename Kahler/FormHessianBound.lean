module

public import Kahler.FormPairCurve

/-! # Spatial estimates for continuous positive forms

The measure is an explicit parameter so a change of density and a
change of coefficients can be verified independently.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Form
open MeasureTheory

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M] [MeasurableSpace M]
  {a : ComplexCover ι κ M} (G : a.Form) (μ : Measure M)

/-- Spatial Laplacian in complex trace convention. -/
def traceTest (z : a.Test4) := G.pair G (testHess z)

def HessianBound (q H : ℝ) : Prop :=
  ∀ z : a.Test4,
    (∫ x, Real.sqrt (G.pair (testHess z) (testHess z) x) ^ q ∂μ) ≤
      H ^ q * ∫ x, |G.traceTest z x| ^ q ∂μ

omit [MeasurableSpace M] in
theorem traceTest_metric (g : a.Potential) (z : a.Test4) (x : M) :
    (metric g).traceTest z x = g.laplacian z.val x :=
  contractTest_metric g z x

variable {G μ}

theorem Positive.bound_two (hp : G.Positive)
    (identity : ∀ z : a.Test4, (∫ x, G.pair (testHess z) (testHess z) x ∂μ) =
      ∫ x, G.traceTest z x ^ 2 ∂μ) : G.HessianBound μ 2 1 := by
  intro z
  simp_rw [Real.rpow_two, Real.sq_sqrt (hp.pair_nonneg (testHess z) _),
    sq_abs, one_pow, one_mul]
  exact (identity z).le

theorem Positive.bound_curve [Unique ι] (hp : G.Positive) (μ : Measure M) (q : ℝ) :
    G.HessianBound μ q 1 := by
  intro z
  simp only [hp.pair_curve, traceTest, Real.one_rpow, one_mul, le_refl]

end Kahler.ComplexCover.Form
