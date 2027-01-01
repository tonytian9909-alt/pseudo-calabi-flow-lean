module

public import Kahler.LinearizedTrace

/-! # Testing the differential of a log density at a single spatial point

An arbitrary bounded evaluation can be used. Differentiability in the
target norm must already be known, and the density identity need hold
only on a neighbourhood of the parameter under consideration.
-/
@[expose] public section
namespace Kahler.MatrixCalculus
open Function Filter
open scoped Topology Matrix.Norms.Operator

variable {E F I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype I] [DecidableEq I]

theorem log_derivative_apply {a : E} {H : E → F} {D : E →L[ℝ] F}
    (d : HasFDerivAt H D a) (ev : F →L[ℝ] ℝ)
    {g : E → Matrix I I ℂ} {J : E →L[ℝ] Matrix I I ℂ} {c : ℝ}
    (metric : HasFDerivAt g J a) (positive : (g a).det ∈ Complex.slitPlane)
    (density : ∀ᶠ u in 𝓝 a, ev (H u) = (Complex.log (g u).det).re - c) (v : E) :
    ev (D v) = relativeReal (g a) (J v) := by
  let z (t : ℝ) := a + t • v
  have h : HasDerivAt z v 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add a)
  have z0 : z 0 = a := by simp [z]
  have dz : HasDerivAt (g ∘ z) (J v) 0 :=
    (show HasFDerivAt g J (z 0) by rwa [z0]).comp_hasDerivAt _ h
  have det := (real_log_det_deriv dz (by rw [comp_apply,z0]; exact positive)).sub_const c
  have dd := ev.hasFDerivAt.comp a d
  rw [← z0] at dd
  have td : Tendsto z (𝓝 0) (𝓝 a) := by rw [← z0]; exact h.continuousAt
  simp only [comp_apply,z0] at det
  exact (dd.comp_hasDerivAt 0 h).unique (det.congr_of_eventuallyEq (td.eventually density))

end Kahler.MatrixCalculus

