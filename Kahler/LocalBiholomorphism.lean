module

public import Kahler.ComplexCoordinates
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Local inverse of a complex coordinate change

The inverse function theorem supplies a partial homeomorphism. Its
source is shrunk so that the forward and inverse maps are both C⁴ on
their respective open domains. The row Jacobian has the determinant
of the complex derivative, with no real-volume factor.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Filter
open scoped Topology Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

structure LocalBiholomorphism (f : E → E) (z : E) where
  chart : OpenPartialHomeomorph E E
  map_eq : ⇑chart = f
  mem : z ∈ chart.source
  smooth : ContDiffOn ℂ 4 f chart.source
  inverse : ContDiffOn ℂ 4 chart.symm chart.target

namespace LocalBiholomorphism
variable {f : E → E} {z : E} (c : LocalBiholomorphism f z)

theorem target : f z ∈ c.chart.target := by
  simpa only [c.map_eq] using c.chart.map_source c.mem

include c in
theorem smooth_at : ContDiffAt ℂ 4 f z :=
  c.smooth.contDiffAt (c.chart.open_source.mem_nhds c.mem)

theorem inverse_at : ContDiffAt ℂ 4 c.chart.symm (f z) :=
  c.inverse.contDiffAt (c.chart.open_target.mem_nhds c.target)

theorem left {x : E} (hx : x ∈ c.chart.source) : c.chart.symm (f x) = x := by
  simpa only [c.map_eq] using c.chart.left_inv hx

theorem right {y : E} (hy : y ∈ c.chart.target) : f (c.chart.symm y) = y := by
  simpa only [c.map_eq] using c.chart.right_inv hy

theorem left_at : c.chart.symm (f z) = z := c.left c.mem

theorem left_germ : (c.chart.symm ∘ f) =ᶠ[𝓝 z] id :=
  (c.chart.open_source.eventually_mem c.mem).mono fun _ hx => c.left hx

theorem right_germ : (f ∘ c.chart.symm) =ᶠ[𝓝 (f z)] id :=
  (c.chart.open_target.eventually_mem c.target).mono fun _ hy => c.right hy

/-- Shrink the source using the two C⁴ germs. No global regularity
outside the original neighbourhood of z is required. -/
def of_derivative [CompleteSpace E] (hf : ContDiffAt ℂ 4 f z) {A : E ≃L[ℂ] E}
    (hd : HasFDerivAt f (A : E →L[ℂ] E) z) : LocalBiholomorphism f z := by
  have hn : (4 : WithTop ℕ∞) ≠ 0 := by norm_num
  let e := hf.toOpenPartialHomeomorph f hd hn
  have hi : ContDiffAt ℂ 4 e.symm (f z) := hf.to_localInverse hd hn
  let U := {x | ContDiffAt ℂ 4 f x ∧ ContDiffAt ℂ 4 e.symm (f x)}
  have hu : z ∈ interior U := mem_interior_iff_mem_nhds.mpr
    ((hf.eventually (by simp)).and (hf.continuousAt.eventually (hi.eventually (by simp))))
  refine ⟨e.restr U, rfl, ⟨hf.mem_toOpenPartialHomeomorph_source hd hn, hu⟩, ?_, ?_⟩
  · intro x hx
    exact (interior_subset (s := U) hx.2).1.contDiffWithinAt
  · intro y hy
    have hx := (e.restr U).map_target hy
    have h := (interior_subset (s := U) hx.2).2
    have he : f ((e.restr U).symm y) = y := (e.restr U).right_inv hy
    rw [he] at h
    exact h.contDiffWithinAt

end LocalBiholomorphism

namespace ComplexCoordinates
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℂ) → ι → ℂ} {z : ι → ℂ}

theorem jac_transpose (h : DifferentiableAt ℂ f z) :
    (jac f z)ᵀ = LinearMap.toMatrix' (fderiv ℂ f z).toLinearMap := by
  ext i k : 1
  rw [Matrix.transpose_apply, jac_apply h, LinearMap.toMatrix'_apply]
  rfl

theorem jac_det (h : DifferentiableAt ℂ f z) : (jac f z).det = (fderiv ℂ f z).det := by
  rw [← Matrix.det_transpose, jac_transpose h, LinearMap.det_toMatrix']

def localBiholomorphism (hf : ContDiffAt ℂ 4 f z) (hu : IsUnit (jac f z).det) :
    LocalBiholomorphism f z := by
  have hd := hf.differentiableAt (by norm_num)
  rw [jac_det hd] at hu
  refine .of_derivative hf
    (A := (fderiv ℂ f z).toContinuousLinearEquivOfDetNeZero hu.ne_zero) ?_
  rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
  exact hd.hasFDerivAt

end ComplexCoordinates
end Kahler
