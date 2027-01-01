module

public import Kahler.FormGradient
public import Mathlib.Topology.Order.Compact

/-! # Uniform sizes of the complex Hessian and its trace

The metric and the scalar test may both vary with a parameter. Joint
continuity of the two scalar contractions suffices to pass to their
maxima on the fixed compact space.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Set

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b : a.Potential)

/-- Supremum of the Hilbert–Schmidt norm of the mixed complex Hessian. -/
def hessianSize (f : M → ℝ) : ℝ := ⨆ x, Real.sqrt (b.hessianPair f f x)

def traceSize (f : M → ℝ) : ℝ := ⨆ x, |b.laplacian f x|

/-- Keep the two contributions separate to avoid a dimension factor
in estimates involving both the trace and the full contraction. -/
def hessianDefect (f : M → ℝ) : ℝ := b.hessianSize f + b.traceSize f

theorem hessianSize_nonneg (f : M → ℝ) : 0 ≤ b.hessianSize f :=
  Real.iSup_nonneg fun _ => Real.sqrt_nonneg _

theorem traceSize_nonneg (f : M → ℝ) : 0 ≤ b.traceSize f :=
  Real.iSup_nonneg fun _ => abs_nonneg _

theorem hessianDefect_nonneg (f : M → ℝ) : 0 ≤ b.hessianDefect f :=
  add_nonneg (b.hessianSize_nonneg f) (b.traceSize_nonneg f)

theorem hessianDefect_zero : b.hessianDefect 0 = 0 := by
  have h (x : M) : b.hessianPair 0 0 x = 0 :=
    (Form.testHess (Test4.const a 0)).contractTest_const b 0 x
  have t (x : M) : b.laplacian 0 x = 0 :=
    (Form.contractTest_metric b (Test4.const a 0) x).symm.trans
      ((Form.metric b).contractTest_const b 0 x)
  simp only [hessianDefect, hessianSize, traceSize, h, t, Real.sqrt_zero, abs_zero,
    Real.iSup_const_zero, add_zero]

variable [CompactSpace M] {f : M → ℝ}

theorem hessianSize_bound (hf : a.Twice f) (x : M) :
    Real.sqrt (b.hessianPair f f x) ≤ b.hessianSize f := by
  have c : Continuous (b.hessianPair f f) :=
    (Form.hess f hf).continuous_contraction (Form.hess f hf) b
  exact le_ciSup (isCompact_range c.sqrt).bddAbove x

theorem traceSize_bound (hf : a.Twice f) (x : M) :
    |b.laplacian f x| ≤ b.traceSize f :=
  le_ciSup (isCompact_range (b.continuous_laplacian hf).abs).bddAbove x

variable {A : Type*} [TopologicalSpace A]

private theorem continuous_maximum (g : A → M → ℝ) (h : Continuous (Function.uncurry g)) :
    Continuous fun p => ⨆ x, g p x := by
  simpa only [image_univ, iSup] using isCompact_univ.continuous_sSup (f := g) h

theorem continuous_hessianDefect (u : A → a.Potential) (v : A → M → ℝ)
    (hpair : Continuous fun z : A × M => (u z.1).hessianPair (v z.1) (v z.1) z.2)
    (hlap : Continuous fun z : A × M => (u z.1).laplacian (v z.1) z.2) :
    Continuous fun p => (u p).hessianDefect (v p) :=
  (continuous_maximum (fun p x => Real.sqrt ((u p).hessianPair (v p) (v p) x)) hpair.sqrt).add
    (continuous_maximum (fun p x => |(u p).laplacian (v p) x|) hlap.abs)

end Kahler.ComplexCover.Potential
