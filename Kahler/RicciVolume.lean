module

public import Kahler.ComplexCurvature
public import Kahler.RicciPairTrace
public import Kahler.GramTrace
public import Kahler.MetricCurvature
import Mathlib.Tactic.Linarith

/-! # Ricci from the J-invariant Hessian of the log density

A parallel constant complex structure lets us sum the curvatures in
two directions. The trace of the connection differentiates log volume,
and curvature pair symmetry makes the two Ricci terms equal.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E}

theorem ricciContraction_logDensity (b : Module.Basis ι ℝ E) (J : E →L[ℝ] E)
    {f : E → ℝ} {c : ℝ} (jj : ∀ v, J (J v) = -v)
    (h : ∀ᶠ y in 𝓝 x, IsMetricAt B y) (d : ContDiffAt ℝ 2 B x)
    (iso : ∀ u v, B x (J u) (J v) = B x u v)
    (lin : ∀ᶠ y in 𝓝 x, ∀ u v, christoffel B y u (J v) = J (christoffel B y u v))
    (hf : ContDiffAt ℝ 2 f x)
    (vol : ∀ᶠ y in 𝓝 x, Real.log (gramDensity b B y) = c + f y)
    (v : E) : ricciContraction (christoffel B) x v v =
      -((fderiv ℝ (fderiv ℝ f) x v v + fderiv ℝ (fderiv ℝ f) x (J v) (J v)) / 2) := by
  have ds := differentiableAt_christoffel (h.mono fun _ hy => hy.2) d
  have sym := (eventually_eventually_nhds.mpr h).mono fun _ hy => christoffel_symm hy
  have sum := ricciContraction_add_complex J jj ds sym lin v
  have inv := ricciContraction_invariant J jj h.self_of_nhds iso ds lin
    (curvature_pair_swap h d) v v
  have der := derivative_trace_christoffel b h d hf vol
  rw [inv, der, der] at sum
  linarith only [sum]

end Kahler
