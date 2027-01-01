module

public import Kahler.JacobianGauge
public import Kahler.UpperClassical
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith

/-! # Regularized logarithms of holomorphic functions

At z the holomorphic scalar conj(h z) h + ε is nonzero even when h z = 0.
Its log squared norm, shifted by a constant, touches the regularized
logarithm from below. Only this supporting function needs a local logarithm.
-/
@[expose] public section
namespace Kahler.ComplexCoordinates
open ComplexHessian Filter
open PotentialChart (complexify)
open scoped ComplexConjugate ComplexOrder Topology

private theorem shifted_cauchy (a b : ℂ) {ε : ℝ} (he : 0 < ε) :
    ‖conj a * b + (ε : ℂ)‖ ^ 2 ≤ (‖a‖ ^ 2 + ε) * (‖b‖ ^ 2 + ε) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  rw [norm_mul, Complex.norm_conj, Complex.norm_of_nonneg he.le]
  linarith only [mul_nonneg he.le (sq_nonneg (‖a‖ - ‖b‖))]

variable {ι : Type*} [Fintype ι] {h : (ι → ℂ) → ℂ} {z : ι → ℂ} {ε : ℝ}

theorem smooth_log_regularized (hh : ContDiffAt ℂ 2 h z) (he : 0 < ε) :
    ContDiffAt ℝ 2 (fun y => Real.log (‖h y‖^2 + ε)) z :=
  (((hh.restrict_scalars ℝ).norm_sq ℂ).add contDiffAt_const).log
    (add_pos_of_nonneg_of_pos (sq_nonneg _) he).ne'

/-- The regularized logarithm is plurisubharmonic, including at zeros of h. -/
theorem gram_log_regularized [DecidableEq ι] (hh : ContDiffAt ℂ 2 h z) (he : 0 < ε) :
    (gram X Y (fun y => (Real.log (‖h y‖^2 + ε) : ℂ)) z).PosSemidef := by
  let g (y) := conj (h z) * h y + (ε : ℂ)
  have pos (y) : 0 < ‖h y‖ ^ 2 + ε := add_pos_of_nonneg_of_pos (sq_nonneg _) he
  have center : g z = ((‖h z‖^2 + ε : ℝ) : ℂ) := by
    rw [Complex.ofReal_add, Complex.ofReal_pow, ← Complex.conj_mul']
  have nz : g z ≠ 0 := center.trans_ne (Complex.ofReal_ne_zero.mpr (pos z).ne')
  have dg : ContDiffAt ℂ 2 g z := (contDiffAt_const.mul hh).add contDiffAt_const
  let f (y) := Real.log (‖h y‖^2 + ε)
  let l (y) := Real.log (‖g y‖^2)
  have df : ContDiffAt ℝ 2 f z := smooth_log_regularized hh he
  have dl : ContDiffAt ℝ 2 l z := ((dg.restrict_scalars ℝ).norm_sq ℂ).log
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr nz))
  have hm : IsLocalMin (f - l) z := by
    filter_upwards [dg.continuousAt.eventually_ne nz] with y hy
    have cmp := Real.log_le_log (pow_pos (norm_pos_iff.mpr hy) 2)
      (shifted_cauchy (h z) (h y) he)
    rw [Real.log_mul (pos z).ne' (pos y).ne'] at cmp
    change f z - Real.log (‖g z‖^2) ≤ f y - Real.log (‖g y‖^2)
    rw [center, Complex.norm_of_nonneg (pos z).le, sq, Real.log_mul (pos z).ne' (pos z).ne']
    change Real.log (‖g y‖^2) ≤ f z + f y at cmp
    change f z - (f z + f z) ≤ f y - Real.log (‖g y‖^2)
    linarith only [cmp]
  have p := gram_posSemidef_of_isLocalMin (u := f - l) (df.sub dl) hm
  have e : complexify (f - l) = complexify f - complexify l :=
    funext fun _ => Complex.ofReal_sub _ _
  have zero : gram X Y (complexify l) z = 0 := gram_log_norm dg nz
  rw [e, gram_sub X Y (f := complexify f) (g := complexify l)
    (contDiff_ofReal df) (contDiff_ofReal dl), zero, sub_zero] at p
  exact p

end Kahler.ComplexCoordinates
