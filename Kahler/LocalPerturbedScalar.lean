module

public import Kahler.FormEnergy
public import Kahler.LocalSmoothPath
import Kahler.OriginalScalar
import Kahler.PerturbedForm

/-! # Scalar curvature of a perturbation on the original atlas

The atlas of local primitives is fixed by the background. The scalar
curvature of each smooth positive perturbation agrees pointwise with
the expression in the original preferred charts.
-/
@[expose] public section
namespace Kahler.ComplexCover.Form.LocallyKahler

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  [CompactSpace M] {a : ComplexCover ι κ M} {G : a.Form}

theorem scalarAt_eq (h : G.LocallyKahler) {f : M → ℝ} (hf : G.smoothPotential 1 f) :
    (Form.metric h.potential).scalarAt f = G.scalarAt f := by
  have reg := hf.charts
  have pos := (Form.smoothPotential_charts_iff.mp hf).2
  rw [inv_one,one_smul] at pos
  obtain ⟨u,rep⟩ := h.represented (fun i => (reg i).of_le (by simp)) pos
  funext x
  have eq := h.scalar_chart (h.addHessian reg pos) (u := u)
    (fun _ _ hy => h.represented_metric rep hy) (a.point_mem x)
  rw [a.point_eq] at eq
  exact (rep.scalarOf_testForm x).trans eq

end Kahler.ComplexCover.Form.LocallyKahler
