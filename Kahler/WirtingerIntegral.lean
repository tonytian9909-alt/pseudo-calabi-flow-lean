module

public import Kahler.RadialIntegral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! # Antiholomorphic differentiation of interval integrals

For increasing limits, the interval and compact-set formulas coincide
for Lebesgue measure. Joint C¹ regularity suffices.
-/
@[expose] public section
namespace Kahler.ComplexHessian
open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b : ℝ} {x : E} {U : Set E} {f : E → ℝ → ℂ}

theorem dbar_intervalIntegral (X Y : E) (op : IsOpen U) (hx : x ∈ U) (le : a ≤ b)
    (df : ContDiffOn ℝ 1 f.uncurry (U ×ˢ Icc a b)) :
    dbar X Y (fun z => ∫ t in a..b, f z t) x =
      ∫ t in a..b, dbar X Y (fun z => f z t) x := by
  simp_rw [intervalIntegral.integral_of_le le, ← integral_Icc_eq_integral_Ioc]
  exact (dbar_setIntegral X Y op isCompact_Icc df hx).1

end Kahler.ComplexHessian
