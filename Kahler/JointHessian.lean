module

public import Kahler.JointTrace
public import Kahler.SpatialOfJoint
import Kahler.JointBoundary

/-! # Spatial Hessians and velocities on parameter domains

Spatial differentiation only uses the openness of each chart source.
Uniqueness of derivatives on the parameter set is needed to recover the
time velocity from the joint derivative.
-/

@[expose] public section
namespace Kahler
open Set Function
open scoped ContDiff Matrix.Norms.Operator

/-- Two spatial Wirtinger derivatives of a family cost two derivatives
of joint regularity. The parameter set need not be open or convex. -/
theorem ComplexHessian.joint_gram_on {T E ι : Type*} [Fintype ι]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set T} {D : Set E} {f : T → E → ℂ} {m : WithTop ℕ∞} (X Y : ι → E)
    (op : IsOpen D) (sm : ContDiffOn ℝ (m+1+1) (uncurry f) (I ×ˢ D)) :
    ContDiffOn ℝ m (uncurry fun r => gram X Y (f r)) (I ×ˢ D) :=
  MatrixCalculus.contDiffOn_entries.mpr fun j k =>
    joint_dz (X j) (Y j) op (joint_dbar_on (X k) (Y k) op sm)

namespace ComplexCover
open ComplexCoordinates

variable {ι κ M : Type*} [Fintype ι] [TopologicalSpace M] {a : ComplexCover ι κ M}

theorem joint_hessian [DecidableEq ι] {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {I : Set T} {U : T → M → ℝ}
    (sm : ∀ i, ContDiffOn ℝ ∞ (fun z : T × (ι → ℂ) => U z.1 (a.e i z.2))
      (I ×ˢ (a.e i).source)) (i : κ) :
    ContDiffOn ℝ ∞ (fun z : T × (ι → ℂ) => a.hessian (U z.1) i z.2)
      (I ×ˢ (a.e i).source) :=
  ComplexHessian.joint_gram_on X Y (f := fun t => PotentialChart.complexify (U t ∘ a.e i))
    (a.e i).open_source ((PotentialChart.smooth_complexify (sm i)).of_le (by simp))

theorem time_velocity_smooth {I : Set ℝ} {U : ℝ → M → ℝ} (unique : UniqueDiffOn ℝ I)
    (sm : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × (ι → ℂ) => U z.1 (a.e i z.2))
      (I ×ˢ (a.e i).source)) (t : ℝ) (ht : t ∈ I) :
    a.SmoothScalar (fun x => derivWithin (fun r => U r x) I t) := by
  intro i
  exact (joint_time_derivative_on (a := a) (U := U) unique sm i).comp
    (contDiffOn_const.prodMk contDiffOn_id) (fun _ hy => ⟨ht,hy⟩)

end ComplexCover
end Kahler
