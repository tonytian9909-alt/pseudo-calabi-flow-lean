module

public import Kahler.CoverRicciChange
public import Kahler.CoverResolvent
public import Kahler.ScalarSymmetry
import Mathlib.Tactic.Abel

/-! # Two Poisson equations related by the logarithmic volume ratio

Subtracting a function from the logarithmic density interchanges the
Ricci trace defect and the scalar curvature defect. This identity does
not require a path of metrics, a choice of mean or a sign condition on
the constant.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace M]
  {a : ComplexCover ι κ M} (b u : a.Potential) {f : M → ℝ}

theorem laplacian_ratio_sub (hf : a.Twice f) (x : M) :
    u.laplacian (b.ratio u - f) x =
      (b.frame u x).traceRicci - u.scalarCurvature x - u.laplacian f x := by
  rw [scalarCurvature, b.traceRicci_change u u, sub_sub_cancel]
  change u.laplacian (fun y => b.ratio u y - f y) x = _
  simpa only [one_mul, neg_one_mul, sub_eq_add_neg] using
    u.laplacian_linear (b.smooth_ratio u) hf 1 (-1) x

theorem curvature_of_trace {R : ℝ} (hf : a.Twice f)
    (eq : ∀ x, u.laplacian f x = (b.frame u x).traceRicci - R) (x : M) :
    u.laplacian (b.ratio u - f) x = R - u.scalarCurvature x := by
  rw [b.laplacian_ratio_sub u hf, eq]
  abel

theorem trace_of_curvature {R : ℝ} (hf : a.Twice f)
    (eq : ∀ x, u.laplacian f x = R - u.scalarCurvature x) (x : M) :
    u.laplacian (b.ratio u - f) x = (b.frame u x).traceRicci - R := by
  rw [b.laplacian_ratio_sub u hf, eq]
  abel

end Kahler.ComplexCover.Potential
