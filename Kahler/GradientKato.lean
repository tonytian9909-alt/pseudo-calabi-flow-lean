module

public import Kahler.WeightedBochner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # First derivative bound for the squared length of a complex gradient

The inverse metric has zero first derivatives at the normal centre.
Only first derivatives of the components of ∂P enter here. This also
covers twice differentiable tests outside the C³ Bochner calculation.
-/
@[expose] public section
namespace Kahler.NormalPair
open ComplexHessian ScalarHessian MatrixCalculus
open scoped ComplexConjugate Matrix.Norms.Operator RealInnerProductSpace

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (s : NormalPair ι E) {P : E → ℂ}

theorem pairing_normSq_of_components (hp : ∀ i, ContDiffAt ℝ 1 (s.component P i) s.x)
    (Z : E → ℂ) :
    s.normalPairing Z (s.normSq P) = s.cross Z (s.pureTerm P) + s.cross Z (s.mixedTerm P) := by
  have tensor : ContDiffAt ℝ 1 (s.gradientTensor P) s.x :=
    contDiffAt_entries.mpr fun i j => (hp i).mul (Complex.conjCLE.contDiff.contDiffAt.comp _ (hp j))
  have split (k : ι) : s.component (s.normSq P) k s.x =
      ∑ i, (s.mixedTerm P i k + s.pureTerm P i k) := by
    unfold normSq component
    rw [s.dz_traceBase (tensor.differentiableAt one_ne_zero)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := (hp i).differentiableAt one_ne_zero
    unfold mixedTerm pureTerm
    rw [conj_dbar _ _ h,dz_eq]
    exact dir_mul _ _ _ h (Complex.conjCLE.differentiableAt.comp s.x h)
  unfold cross
  rw [← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp only [normalPairing,split,inner_sum,inner_add_right,add_comm]

/-- Cauchy–Schwarz for the two Hessian blocks. No positivity of the
gradient length is assumed, so critical points are included. -/
theorem normSq_gradient_bound (hp : ContDiffAt ℝ 2 P s.x) :
    (s.normSq (s.normSq P) s.x).re ≤
      (s.normSq P s.x).re * (2 * (s.pureEnergy P + s.mixedEnergy P)) := by
  let Z := s.normSq P
  have split := s.pairing_normSq_of_components (P := P)
    (fun i => contDiff_dz _ _ hp (by norm_num)) Z
  have p := s.pure_cross_le Z P
  have m := s.mixed_cross_le Z P
  change s.normalPairing Z Z = _ at split
  rw [s.normalPairing_self] at split p m
  rcases (s.normSq_nonneg Z).eq_or_lt with zero | pos
  · exact zero.symm.trans_le (mul_nonneg (s.normSq_nonneg P)
      (mul_nonneg zero_le_two (add_nonneg (s.pureEnergy_nonneg P) (s.mixedEnergy_nonneg P))))
  apply (mul_le_mul_iff_right₀ pos).mp
  calc
    _ = (s.cross Z (s.pureTerm P) + s.cross Z (s.mixedTerm P))^2 := by
      change (s.normSq Z s.x).re * (s.normSq Z s.x).re = _
      rw [← sq,split]
    _ ≤ 2 * ((s.cross Z (s.pureTerm P))^2 + (s.cross Z (s.mixedTerm P))^2) := by
      linarith only [sq_nonneg (s.cross Z (s.pureTerm P) - s.cross Z (s.mixedTerm P))]
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left (add_le_add p m) zero_le_two).trans_eq ?_
      ring

end Kahler.NormalPair
