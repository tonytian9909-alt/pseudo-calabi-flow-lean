module

public import Kahler.GramPositive
public import Kahler.MetricChristoffel
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The connection trace differentiates the log volume density

A fixed multiplicative scale on the density disappears. The second
derivative statement only needs the density formula in a neighborhood.
-/
@[expose] public section
namespace Kahler
open Filter
open scoped Topology

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (b : Module.Basis ι ℝ E) {B : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E}

theorem trace_christoffel (h : ∀ᶠ y in 𝓝 x, IsMetricAt B y) (d : DifferentiableAt ℝ B x)
    (v : E) : LinearMap.trace ℝ E (christoffel B x v).toLinearMap =
      fderiv ℝ (fun y => Real.log (gramDensity b B y)) x v := by
  have hp := gramDensity_pos b h.self_of_nhds.1 h.self_of_nhds.2
  obtain ⟨dr, eq⟩ := gramDensity_variation b d hp (christoffel_compatible h d v)
  rw [fderiv.log dr hp.ne']
  change _ = (gramDensity b B x)⁻¹ * fderiv ℝ (gramDensity b B) x v
  rw [eq, inv_mul_cancel_left₀ hp.ne']

theorem derivative_trace_christoffel {f : E → ℝ} {c : ℝ}
    (h : ∀ᶠ y in 𝓝 x, IsMetricAt B y) (d : ContDiffAt ℝ 2 B x)
    (hf : ContDiffAt ℝ 2 f x)
    (vol : ∀ᶠ y in 𝓝 x, Real.log (gramDensity b B y) = c + f y) (u v : E) :
    fderiv ℝ (fun y => LinearMap.trace ℝ E (christoffel B y v).toLinearMap) x u =
      fderiv ℝ (fderiv ℝ f) x u v := by
  have germ : (fun y => LinearMap.trace ℝ E (christoffel B y v).toLinearMap) =ᶠ[𝓝 x]
      fun y => fderiv ℝ f y v := by
    filter_upwards [eventually_eventually_nhds.mpr h, d.eventually (by simp),
      eventually_eventually_nhds.mpr vol] with y hy dy vy
    have eq : (fun t => Real.log (gramDensity b B t)) =ᶠ[𝓝 y] fun t => c + f t := vy
    rw [trace_christoffel b hy (dy.differentiableAt (by norm_num)), eq.fderiv_eq,
      fderiv_const_add]
  have df := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [germ.fderiv_eq, fderiv_clm_apply df (differentiableAt_const v)]
  simp

end Kahler
