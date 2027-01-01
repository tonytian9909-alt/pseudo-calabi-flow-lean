module

public import Kahler.RealMetricTransition
public import Kahler.UpperClassical
import Mathlib.Tactic.Ring

/-! # Real form of a complex Hessian

The real metric is twice the real part of the Levi pairing. The
reversed arguments come from the row convention for the complex Jacobian.
-/

@[expose] public section
namespace Kahler.MatrixCalculus
open ComplexCoordinates ComplexHessian Matrix Filter
open PotentialChart (complexify)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → ℂ} {f : (ι → ℂ) → ℝ}

/-- Chart metric with the Levi form convention of TauCeti. -/
theorem realMetricForm_gram_eq_leviForm (hf : ContDiffAt ℝ 2 f x) (u v : ι → ℂ) :
    realMetricForm (gram X Y (complexify f) x) u v =
      2 * (TauCeti.leviForm f x v u).re := by
  rw [realMetricForm_apply, gram_pairing_eq_leviForm hf]

/-- With the convention `ω = i∂∂̄f`, the real metric is the J-invariant
part of the real Hessian. -/
theorem realMetricForm_gram (hf : ContDiffAt ℝ 2 f x) (u v : ι → ℂ) :
    realMetricForm (gram X Y (complexify f) x) u v =
      (fderiv ℝ (fderiv ℝ f) x u v +
        fderiv ℝ (fderiv ℝ f) x (Complex.I • u) (Complex.I • v)) / 2 := by
  rw [realMetricForm_gram_eq_leviForm hf, TauCeti.re_leviForm_apply,
    hf.isSymmSndFDerivAt (by simp) v u,
    hf.isSymmSndFDerivAt (by simp) (Complex.I • v) (Complex.I • u)]
  ring

end Kahler.MatrixCalculus
