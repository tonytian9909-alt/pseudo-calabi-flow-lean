module

public import Kahler.RealPrincipal
public import Kahler.LichnerowiczEnergy
import Kahler.MatrixInverse
import Mathlib.Tactic.NormNum

/-! # The density-weighted complex Laplacian in a real chart

The weight is the determinant density for chart Haar measure. The
Wirtinger factors in the real principal symbol already implement the
normalization of the complex Laplacian.
-/
@[expose] public section
noncomputable section
namespace Kahler
open ComplexCoordinates ComplexHessian MatrixCalculus
open scoped ComplexOrder Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Hess" => (Schauder.Hess (ι → ℂ))
local instance : NormedAddCommGroup Hess := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ Hess := ContinuousLinearMap.toNormedSpace

/-- Inversion is smooth at every invertible metric. The contraction
after inversion is linear, so any prescribed order is available. -/
theorem ComplexHessian.principalSymbol_contDiffAt_order {g : Matrix ι ι ℂ}
    (hg : IsUnit g.det) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n principalSymbol g := by
  have inv : ContDiffAt ℝ n (fun M : Matrix ι ι ℂ => M⁻¹) g :=
    contDiff_inv (g := id) contDiffAt_id hg
  exact contDiffAt_const.clm_comp
    (((ContinuousLinearMap.mul ℝ (Matrix ι ι ℂ)).contDiff.contDiffAt.comp g inv).clm_comp
      contDiffAt_const)

namespace ComplexCover.Potential
variable {κ M : Type*} [TopologicalSpace M] {a : ComplexCover ι κ M} (b : a.Potential)

/-- Two continuous derivatives of the coefficients follow from a C⁴
potential on the source of the chart. -/
theorem smooth_laplaceSymbol (i : κ) :
    ContDiffOn ℝ 2 (fun y => b.density i y • principalSymbol (b.metric i y))
      (a.e i).source := by
  intro y hy
  have d : ContDiffAt ℝ 2 (b.metric i) y :=
    contDiff_gram X Y (b.smooth_at hy) (by norm_num)
  have ρ : ContDiffAt ℝ 2 (b.density i) y :=
    Complex.reCLM.contDiff.contDiffAt.comp y (contDiffAt_det d)
  have unit := isUnit_iff_ne_zero.mpr (b.metric_det_pos hy).ne'
  exact (ρ.smul ((principalSymbol_contDiffAt_order unit 2).comp y d)).contDiffWithinAt

/-- Only the C² germ of the scalar in the chosen chart is needed. -/
theorem laplaceSymbol_apply_at (i : κ) {f : M → ℝ} {y : ι → ℂ}
    (hy : y ∈ (a.e i).source) (hf : ContDiffAt ℝ 2 (f ∘ a.e i) y) :
    (b.density i y • principalSymbol (b.metric i y))
        (fderiv ℝ (fderiv ℝ (f ∘ a.e i)) y) =
      b.density i y * b.laplacian f (a.e i y) := by
  change b.density i y * principalSymbol (b.metric i y)
    (fderiv ℝ (fderiv ℝ (f ∘ a.e i)) y) = _
  rw [principalSymbol_apply, ← gram_eq_fromRealSecond hf, b.laplacian_chart_at hy hf]
  rfl

theorem laplaceSymbol_apply (i : κ) (z : a.Test4) {y : ι → ℂ}
    (hy : y ∈ (a.e i).source) :
    (b.density i y • principalSymbol (b.metric i y))
        (fderiv ℝ (fderiv ℝ (z.val ∘ a.e i)) y) =
      b.density i y * b.laplacian z.val (a.e i y) :=
  b.laplaceSymbol_apply_at i hy ((Test4.twice z i).contDiffAt ((a.e i).open_source.mem_nhds hy))

end ComplexCover.Potential
end Kahler
