module

public import Kahler.EuclideanSchauder
public import Kahler.ComplexHessianMap
public import Kahler.LinearizedTrace
import Kahler.HolderSpaces.LittleSuperposition
import Kahler.MatrixInverse

/-! # Relative trace on little Hölder fields

Inversion is evaluated only on the open set of nonsingular matrices.
After fixing the metric, contraction is linear in the second derivative
and does not require symmetry of the input field.
-/
@[expose] public section
noncomputable section
namespace Kahler.Little
open MatrixCalculus Schauder
open scoped ContDiff Matrix.Norms.Operator ComplexOrder

variable {I X : Type*} [Fintype I] [DecidableEq I] [MetricSpace X] [CompactSpace X] {β : ℝ}
local notation "Mat" => Matrix I I ℂ

private def contract {A D : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup D] [NormedSpace ℝ D]
    (tr : A →L[ℝ] ℝ) (mul : A →L[ℝ] A →L[ℝ] A) (L : D →L[ℝ] A) :
    A →L[ℝ] D →L[ℝ] ℝ :=
  let p := (ContinuousLinearMap.compL ℝ A A ℝ tr).comp mul
  (p.flip.comp L).flip

/-- Contract a linear matrix-valued field against the inverse metric. -/
theorem relative_trace_field {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (g : Space β X Mat) (unit : ∀ x, (ev x g).det ≠ 0) (L : D →L[ℝ] Mat) :
    ∃ T : Space β X D →L[ℝ] Space β X ℝ,
      ∀ d x, ev x (T d) = relativeReal (ev x g) (L (ev x d)) := by
  let U := {A : Mat | A.det ≠ 0}
  have op : IsOpen U := isOpen_ne_fun continuous_id.matrix_det continuous_const
  have inv : ContDiffOn ℝ ∞ (fun A : Mat => A⁻¹) U :=
    fun _ h => (MatrixCalculus.contDiff_inv (g := id) contDiffAt_id
      (isUnit_iff_ne_zero.mpr h)).contDiffWithinAt
  let tr := Complex.reCLM.comp (Matrix.traceLinearMap I ℝ ℂ).toContinuousLinearMap
  let b := contract tr (ContinuousLinearMap.mul ℝ Mat) L
  refine ⟨bilinear b (subst (fun A : Mat => A⁻¹) g), fun d x => ?_⟩
  rw [ev_bilinear, subst_apply op inv (u := g) unit]
  rfl

theorem trace_hessian (g : Space β X Mat) (pos : ∀ x, (ev x g).PosDef) :
    ∃ T : Space β X (Hess (I → ℂ)) →L[ℝ] Space β X ℝ,
      ∀ d x, ev x (T d) =
        relativeReal (ev x g) (ComplexHessian.fromRealSecond (ev x d)) :=
  relative_trace_field g (fun x => (pos x).det_pos.ne') ComplexHessian.fromRealSecond

end Kahler.Little
