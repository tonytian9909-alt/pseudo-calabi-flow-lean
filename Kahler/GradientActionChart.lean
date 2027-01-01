module

public import Kahler.GradientHolomorphic
public import Kahler.GradientAction

/-! # Gradient pairings as vector field derivatives

The real metric dual differentiates a function with twice the real
Hermitian pairing. This fixes the normalization of the real vector
field used to test the velocity in any chart.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Matrix ComplexCoordinates ComplexHessian MatrixCalculus Filter
open scoped Topology RealInnerProductSpace ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem transport_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : E → E} {F G : E → ℝ} {x u v : E}
    (dg : DifferentiableAt ℂ g x) (dG : DifferentiableAt ℝ G (g x))
    (e : F =ᶠ[𝓝 x] G ∘ g) (du : fderiv ℂ g x u = v) :
    fderiv ℝ F x u = fderiv ℝ G (g x) v := by
  rw [e.fderiv_eq, fderiv_comp _ dG (dg.restrictScalars ℝ), dg.fderiv_restrictScalars ℝ,
    ContinuousLinearMap.comp_apply, ← du]
  rfl

namespace ComplexCover.Potential
variable {κ M : Type*} [TopologicalSpace M] {a : ComplexCover ι κ M}
  (b : a.Potential) {u v : M → ℝ} {i : κ} {z : ι → ℂ}

theorem chartMetricGradient_smul (u : M → ℝ) (r : ℝ) (hi : z ∈ (a.e i).source) :
    b.chartMetricGradient (r • u) i z = r • b.chartMetricGradient u i z := by
  have pos := realMetricForm_pos (show (b.metric i z).PosDef from b.positive i _ hi)
  change metricGradient _ (fderiv ℝ (r • (u ∘ a.e i)) z) = r • metricGradient _ _
  rw [fderiv_const_smul_field, Pi.smul_apply, metricGradient_eq_inverse pos,
    metricGradient_eq_inverse pos, map_smul]

variable (hu : a.Twice u) (hv : a.Twice v)
include hu hv

theorem gradientAction_point (x : M) :
    fderiv ℝ (v ∘ a.e (a.index x)) (a.point x)
      (b.chartMetricGradient u (a.index x) (a.point x)) = 2 * b.gradientAction u v x := by
  let c := b.coordinates b x
  let s := b.frame b x
  have df := ((hv (a.index x)).contDiffAt ((a.e _).open_source.mem_nhds
    (b.param_mem b x).self_of_nhds)).differentiableAt (by norm_num)
  have h := transport_derivative (g := c.map) (x := 0) (F := v ∘ b.param b x)
    (c.coord.smooth_at.differentiableAt (by norm_num)) df EventuallyEq.rfl
    (b.chartMetricGradient_frame hu x).self_of_nhds
  rw [c.center] at h
  have d := b.param_diff b (f := v) (fun i => (hv i).of_le (by norm_num)) x
  rw [← h, fderiv_real_apply d]
  change 2 * (s.raised (b.pull b u x) s.x ⬝ᵥ
    ScalarHessian.grad s.X s.Y (b.pull b v x) s.x).re = _
  rw [NormalPair.raised, s.inverseBase_eq, one_mulVec, dotProduct, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.star_apply, mul_comm]
  rfl

theorem gradientAction_chart (hi : z ∈ (a.e i).source) :
    fderiv ℝ (v ∘ a.e i) z (b.chartMetricGradient u i z) =
      2 * b.gradientAction u v (a.e i z) := by
  let x := a.e i z
  have tr : ContDiffAt ℂ 4 (a.tr i (a.index x)) z := a.transition _ _ _ hi (a.mem x)
  exact (transport_derivative (tr.differentiableAt (by norm_num))
    (((hv (a.index x)).contDiffAt ((a.e _).open_source.mem_nhds (a.point_mem x))).differentiableAt
      (by norm_num)) ((a.tr_local hi (a.mem x)).symm.mono fun _ he => congrArg v he)
    (b.chartMetricGradient_transition hu hi (a.mem x))).trans (b.gradientAction_point hu hv x)

end ComplexCover.Potential
end Kahler
