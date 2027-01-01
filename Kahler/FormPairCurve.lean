module

public import Kahler.FormPairBound

/-! # Hermitian contractions on a complex curve

In a single complex dimension every endomorphism acts by its trace.
The identity is pointwise and so applies at every moment exponent.
-/
@[expose] public section
namespace Kahler
open Matrix MatrixCalculus
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Unique ι]

/-- One real trace suffices for the real part of the product to factor. -/
theorem MatrixCalculus.relativePair_curve {G D : Matrix ι ι ℂ}
    (hg : G.IsHermitian) (hd : D.IsHermitian) (E : Matrix ι ι ℂ) :
    relativePair G D E = relativeReal G D * relativeReal G E := by
  have tr (A B : Matrix ι ι ℂ) : (A * B).trace = A.trace * B.trace := by
    simp only [trace, Fintype.sum_unique, diag_apply, Matrix.mul_apply]
  have real : conj (G⁻¹ * D).trace = (G⁻¹ * D).trace := by
    rw [← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul, hg.inv.eq, hd.eq,
      trace_mul_comm]
  rw [relativePair, Matrix.mul_assoc _ _ E, tr, Complex.mul_re,
    Complex.conj_eq_iff_im.mp real, zero_mul, sub_zero]
  rfl

namespace ComplexCover.Form
variable {κ M : Type*} [TopologicalSpace M] {a : ComplexCover ι κ M} {G : a.Form}

theorem Positive.pair_curve_mul (hp : G.Positive) (D E : a.Form) (x : M) :
    G.pair D E x = G.pair G D x * G.pair G E x := by
  rw [hp.pair_self D x, hp.pair_self E x]
  exact relativePair_curve (G.herm _ _ (a.point_mem x)) (D.herm _ _ (a.point_mem x)) _

theorem Positive.pair_curve (hp : G.Positive) (D : a.Form) (x : M) :
    Real.sqrt (G.pair D D x) = |G.pair G D x| := by
  rw [hp.pair_curve_mul D D x, ← sq, Real.sqrt_sq_eq_abs]

end ComplexCover.Form
end Kahler
