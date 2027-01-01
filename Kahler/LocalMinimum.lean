module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Calculus.DerivativeTest
import Mathlib.Tactic.NormNum

/-! # The real Hessian at a local minimum -/
@[expose] public section
namespace Kahler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → ℝ} {x : E}

/-- The chart test only needs differentiability near the minimum. -/
theorem d2_nonneg (h : ContDiffAt ℝ 2 u x) (hm : IsLocalMin u x) (v : E) :
    0 ≤ fderiv ℝ (fderiv ℝ u) x v v := by
  exact TauCeti.fderiv_fderiv_self_nonneg_of_isLocalMin
    ((h.eventually (by norm_num)).mono fun _ hy => hy.differentiableAt (by norm_num)) hm v

end Kahler
