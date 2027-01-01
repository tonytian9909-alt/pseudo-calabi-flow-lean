module

public import Kahler.Parabolic.FrozenCover
public import Kahler.ForwardTime
public import Kahler.JointCover

/-! # Varying the second metric in a fixed background frame

The frame is normal for b and diagonalizes u at the centre. A third
potential v can be evaluated and differentiated in this same chart.
Only the value of the contracted scalar is transported to the frame
chosen for (b,v). No derivatives of the choice of frame are used.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Filter Set ComplexHessian ComplexCoordinates MatrixCalculus
open scoped Topology ComplexOrder Matrix.Norms.Operator

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b u : a.Potential)

variable {I : Set ℝ} {p : ℝ → a.Potential} (op : IsOpen I)
  (d : ∀ i, ContDiffOn ℝ 4 (fun z : ℝ × (ι → ℂ) => (p z.1).v i z.2)
    (I ×ˢ (a.e i).source))
include op d

theorem joint_frozen {t : ℝ} (ht : t ∈ I) (x : M) :
    ContDiffAt ℝ 4 (Function.uncurry fun r => b.frozen u (p r) x) (t,0) := by
  let c := b.coordinates u x
  have dc : ContDiffAt ℝ 4 (fun z : ℝ × (ι → ℂ) => (z.1,c.map z.2)) (t,0) :=
    contDiffAt_fst.prodMk ((c.coord.smooth_at.restrict_scalars ℝ).comp (t,0) contDiffAt_snd)
  have h := (PotentialChart.smooth_complexify (d (a.index x))).contDiffAt
    ((op.prod (a.e _).open_source).mem_nhds (show (t, c.map 0) ∈ I ×ˢ (a.e (a.index x)).source
      from ⟨ht, (b.param_mem u x).self_of_nhds⟩))
  have e := h.comp (t,0) dc
  exact e

theorem joint_frame_S (i : κ) :
    ContDiffOn ℝ 2 (Function.uncurry fun r y => Wedge.trace (b.frame (p r) (a.e i y)).a)
      (I ×ˢ (a.e i).source) := by
  intro z hz
  have hg := (joint_metric p op d i).contDiffAt ((op.prod (a.e i).open_source).mem_nhds hz)
  have hb : ContDiffAt ℝ 2 (b.metric i) z.2 := contDiff_gram X Y (b.smooth_at hz.2) (by norm_num)
  have hi := (contDiff_inv hb (isUnit_iff_ne_zero.mpr (b.metric_det_pos hz.2).ne')).comp
    z contDiffAt_snd
  have dt := (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap.contDiff.contDiffAt.comp z
    (hi.mul hg)
  refine ((Complex.reCLM.contDiff.contDiffAt.comp z dt).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [continuousAt_snd.eventually ((a.e i).open_source.mem_nhds hz.2)] with w hw
  exact ((p w.1).frame_T_swap b (a.e i w.2)).symm.trans
    (congrArg Complex.re ((p w.1).frame_T_chart b hw))

end Kahler.ComplexCover.Potential
