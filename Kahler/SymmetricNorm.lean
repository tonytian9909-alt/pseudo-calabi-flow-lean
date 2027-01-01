module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-! # Sharp operator norm bounds from a dense set of tests

Extend the quadratic inequality by continuity before dividing by the
squared norm. This allows zero among the tests and needs no structure
on the set indexing them.
-/
@[expose] public section
namespace Kahler
open scoped RealInnerProductSpace

/-- A self-adjoint operator has the same bound as its absolute Rayleigh quotient. -/
theorem opNorm_le_of_dense_quadratic {Z H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (R : H →L[ℝ] H) (adj : IsSelfAdjoint R)
    {d : Z → H} (dense : DenseRange d) {C : ℝ} (hc : 0 ≤ C)
    (bound : ∀ z, |⟪d z, R (d z)⟫| ≤ C * ‖d z‖ ^ 2) : ‖R‖ ≤ C := by
  have all : ∀ x : H, |⟪x, R x⟫| ≤ C * ‖x‖ ^ 2 :=
    isClosed_property dense (isClosed_le (continuous_id.inner R.continuous).abs
      (continuous_const.mul (continuous_norm.pow 2))) bound
  rw [R.norm_eq_iSup_rayleighQuotient adj.isSymmetric]
  refine ciSup_le fun x => ?_
  rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
    abs_div, abs_sq]
  exact div_le_of_le_mul₀ (sq_nonneg _) hc (by simpa [real_inner_comm x] using all x)

end Kahler
