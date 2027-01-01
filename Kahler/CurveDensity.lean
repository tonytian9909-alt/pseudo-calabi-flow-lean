module

public import Kahler.TraceOrder
import Kahler.CofactorFrame

/-! # The complex Monge–Ampère equation on a curve

On a curve the trace and the determinant of the relative metric
are the same eigenvalue. Subtracting the background trace gives
the complex Laplacian without a volume or energy normalization.
-/

@[expose] public section
namespace Kahler.ComplexCover.Potential

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} {b u : a.Potential} {φ : X → ℝ}

/-- Trace of u with respect to b, even when the classes differ. -/
theorem curve_trace (b u : a.Potential) (one : Fintype.card ι = 1) (x : X) :
    Wedge.trace (u.frame b x).w = Real.exp (b.ratio u x) := by
  obtain ⟨inst⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp one
  have e := (b.frame u x).density_prod.symm.trans (b.frame u x).density_exp
  change _ = Real.exp ((b.frame u x).F 0).re at e
  rw [b.F_eq u x, Complex.ofReal_re, Fintype.prod_unique] at e
  rw [u.frame_trace_swap, Wedge.trace, Fintype.sum_unique, e]

namespace Represents

theorem curve_laplacian (h : b.Represents u φ) (one : Fintype.card ι = 1) (x : X) :
    b.laplacian φ x = Real.exp (b.ratio u x) - 1 := by
  rw [h.laplacian_along, b.frame_T_self, u.frame_T_re, b.curve_trace u one, one, Nat.cast_one]

theorem curve_laplacian_add_one_pos (h : b.Represents u φ) (one : Fintype.card ι = 1) (x : X) :
    0 < b.laplacian φ x + 1 := by
  rw [h.curve_laplacian one x, sub_add_cancel]
  exact Real.exp_pos _

theorem curve_log_laplacian (h : b.Represents u φ) (one : Fintype.card ι = 1) (x : X) :
    Real.log (b.laplacian φ x + 1) = b.ratio u x := by
  rw [h.curve_laplacian one x, sub_add_cancel, Real.log_exp]

end Represents

end Kahler.ComplexCover.Potential
