module

public import Kahler.FormPotential

/-! # Relative trace and smoothness of a Hermitian form -/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Matrix ComplexCoordinates MatrixCalculus
open scoped ContDiff Topology Matrix.Norms.Operator ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b : a.Potential)

theorem formTrace_chart (T : a.Form) {i : κ} {y : ι → ℂ} (hy : y ∈ (a.e i).source) :
    b.formTrace T (a.e i y) = relativeReal (b.metric i y) (T.coeff i y) := by
  have hj := a.mem (a.e i y)
  exact congrArg Complex.re (relative_trace_change (a.tr_unit hy hj)
    (b.congruence hy hj) (T.change hy hj)).symm

/-- A smooth test form has a smooth scalar trace in a smooth metric.
The coefficients need not have local primitives. -/
theorem smooth_formTrace {T : a.Form} (hb : b.Smooth)
    (hT : ∀ i, ContDiffOn ℝ ∞ (T.coeff i) (a.e i).source) : a.SmoothScalar (b.formTrace T) := by
  intro i
  have g := (Form.locallyKahler_metric hb).primitive.smooth i
  suffices reg : ContDiffOn ℝ ∞ (fun y => relativeReal (b.metric i y) (T.coeff i y))
      (a.e i).source from reg.congr fun _ hy => b.formTrace_chart T hy
  intro y hy
  have mem := (a.e i).open_source.mem_nhds hy
  have d := contDiff_inv (g.contDiffAt mem) (isUnit_iff_ne_zero.mpr (b.metric_det_pos hy).ne')
  have c := (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap.contDiff.contDiffAt.comp y
    (d.mul ((hT i).contDiffAt mem))
  exact (Complex.reCLM.contDiff.contDiffAt.comp y c).contDiffWithinAt

end Kahler.ComplexCover.Potential
