module

public import Kahler.ScalarSymmetry
public import Kahler.TestForm

/-! # Scalar curvature from local coefficients

The formula uses the selected chart at each point. Agreement with the
metric of a potential identifies it with the intrinsic scalar curvature.
-/

@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open ComplexCoordinates ComplexHessian MatrixCalculus Filter
open scoped Topology

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]

/-- Trace of −∂∂̄ log det θ with respect to θ in the selected chart. -/
def scalarOf (a : ComplexCover ι κ M) (θ : κ → (ι → ℂ) → Matrix ι ι ℂ) (x : M) : ℝ :=
  let i := a.index x
  let y := a.point x
  ((θ i y)⁻¹ * (-gram X Y (logDet (θ i)) y)).trace.re

variable {a : ComplexCover ι κ M} {θ η : κ → (ι → ℂ) → Matrix ι ι ℂ}

/-- Extensions of the coefficients outside their chart domains do not affect the result. -/
theorem scalarOf_congr (h : ∀ i y, y ∈ (a.e i).source → θ i y = η i y) (x : M) :
    a.scalarOf θ x = a.scalarOf η x := by
  have he : logDet (θ (a.index x)) =ᶠ[𝓝 (a.point x)] logDet (η (a.index x)) := by
    filter_upwards [(a.e (a.index x)).open_source.mem_nhds (a.point_mem x)] with y hy
    rw [logDet, logDet, h _ _ hy]
  simp only [scalarOf, h _ _ (a.point_mem x), gram_congr X Y he]

theorem Potential.scalarOf_eq (u : a.Potential)
    (h : ∀ i y, y ∈ (a.e i).source → u.metric i y = θ i y) (x : M) :
    a.scalarOf θ x = u.scalarCurvature x :=
  (scalarOf_congr h x).symm.trans (u.formTrace_ricci x)

theorem Potential.Represents.scalarOf_testForm {u v : a.Potential} {f : M → ℝ}
    (h : u.Represents v f) (x : M) :
    a.scalarOf (a.testForm u.metric f) x = v.scalarCurvature x := by
  apply v.scalarOf_eq
  intro i y hy
  rw [testForm, h.gram hy, add_sub_cancel]

end Kahler.ComplexCover
