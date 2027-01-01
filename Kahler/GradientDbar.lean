module

public import Kahler.Dbar.DbarVectorChange
public import Kahler.Dbar.DbarFrameBound
public import Kahler.GradientHolomorphic
public import Kahler.Dbar.FlatDbar
public import Kahler.FrameInChart
import Mathlib.Tactic.NormNum

/-! # Local L² densities of a gradient and its antiholomorphic derivative

Keep the metric and inverse-metric factors explicit. They can be
bounded uniformly on an interior ball independently of the test.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Filter Matrix ComplexCoordinates ComplexHessian MatrixCalculus MixedGradient
open PotentialChart (complexify smooth_complexify)
open scoped Topology Matrix.Norms.Operator ComplexOrder ComplexConjugate RealInnerProductSpace

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b : a.Potential) {f : M → ℝ} {i : κ} {z : ι → ℂ}
  (hf : a.Twice f)
include hf

theorem contDiffAt_chartMetricGradient (hi : z ∈ (a.e i).source) :
    ContDiffAt ℝ 1 (b.chartMetricGradient f i) z := by
  have d := (smooth_complexify (hf i)).contDiffAt ((a.e i).open_source.mem_nhds hi)
  have g : ContDiffAt ℝ 1 (b.metric i) z := contDiff_gram X Y (b.smooth_at hi) (by norm_num)
  have gi := contDiff_inv g (isUnit_iff_ne_zero.mpr (b.metric_det_pos hi).ne')
  have raised : ContDiffAt ℝ 1 (fun y => star ((b.metric i y)⁻¹ *ᵥ
      ScalarHessian.grad X Y (complexify (f ∘ a.e i)) y)) z := by
    apply contDiffAt_pi.mpr
    intro j
    refine Complex.conjCLE.contDiff.contDiffAt.comp _ ?_
    exact ContDiffAt.sum fun k _ => (contDiffAt_entries.mp gi j k).mul
      (contDiff_dz (X k) (Y k) d (by norm_num))
  exact raised.congr_of_eventuallyEq (((a.e i).open_source.eventually_mem hi).mono
    fun _ h => b.chartMetricGradient_eq hf h)

theorem chartMetricGradient_fromNormal {x : M} (hx : x ∈ (a.e i).target) :
    let s := b.frame b x
    let g := b.fromNormal b x i
    ∀ᶠ y in 𝓝 0, fderiv ℂ g y (s.raised (b.pull b f x) y) = b.chartMetricGradient f i (g y) := by
  intro s g
  have smooth : ContDiffAt ℂ 4 g 0 := b.fromNormal_smooth b hx
  have mem : g 0 ∈ (a.e i).source := by
    rw [show g 0 = _ from b.fromNormal_center b x i]
    exact (a.e i).map_target hx
  have e : b.pull b f x =ᶠ[𝓝 0] complexify (f ∘ a.e i) ∘ g :=
    (b.fromNormal_local b hx).mono fun _ h => congrArg (complexify f) h.symm
  filter_upwards [b.fromNormal_metrics b hx, smooth.eventually (by simp),
    smooth.continuousAt.eventually ((a.e i).open_source.eventually_mem mem),
    e.eventuallyEq_nhds] with y hm hy hmem he
  rw [b.chartMetricGradient_eq hf hmem]
  refine raised_gradient_change (hy.differentiableAt (by norm_num)) hm.1 hm.2.2
    (v := ScalarHessian.grad X Y (complexify (f ∘ a.e i)) (g y))
    ((ScalarHessian.grad_congr X Y he).trans ?_)
  exact (hol (hy.of_le (by norm_num))).gradient (((smooth_complexify (hf i)).contDiffAt
    ((a.e i).open_source.mem_nhds hmem)).differentiableAt (by norm_num))

private theorem normal_mass (x : M) :
    mass ((b.frame b x).raised (b.pull b f x) 0) = b.gradEnergy f x := by
  let s := b.frame b x
  have hf₁ i := (hf i).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  refine Eq.trans ?_ ((s.normalPairing_self _).trans (b.frame_normSq_swap b hf₁ x))
  change mass (s.raised (b.pull b f x) s.x) = _
  rw [NormalPair.raised, s.inverseBase_eq, one_mulVec]
  simp only [mass, NormalPair.normalPairing, Pi.star_apply, norm_star, real_inner_self_eq_norm_sq]
  rfl

private theorem normal_dbar_energy (x : M) :
    energy (dbarMatrix ((b.frame b x).raised (b.pull b f x)) 0) = b.pureHessian f x := by
  rw [pureHessian, NormalPair.pureEnergy_eq_dbar_raised _ (b.smooth_pull b (by norm_num) hf x)]
  unfold energy mass
  rw [Finset.sum_comm]
  rfl

omit hf in
private theorem normal_identity (hi : z ∈ (a.e i).source) :
    let A := jac (b.fromNormal b (a.e i z) i) 0
    IsUnit A.det ∧ A * b.metric i z * Aᴴ = 1 := by
  obtain ⟨unit,_,metric⟩ := (b.fromNormal_metrics b ((a.e i).map_source hi)).self_of_nhds
  rw [b.fromNormal_at b hi] at metric
  exact ⟨unit, metric.symm.trans (b.frame b _).base⟩

theorem chartMetricGradient_component_sq (hi : z ∈ (a.e i).source) (j : ι) :
    ‖b.chartMetricGradient f i z j‖^2 ≤ ((b.metric i z)⁻¹ j j).re * b.gradEnergy f (a.e i z) := by
  have hx := (a.e i).map_source hi
  have e := (b.chartMetricGradient_fromNormal hf hx).self_of_nhds
  rw [b.fromNormal_at b hi, fderiv_vecMul ((b.fromNormal_smooth b hx).differentiableAt
    (by norm_num))] at e
  rw [← e, ← b.normal_mass hf]
  exact frame_vector_bound (b.normal_identity hi).1 (b.normal_identity hi).2 _ j

theorem dbar_chartMetricGradient_component_sq (hi : z ∈ (a.e i).source) (k j : ι) :
    ‖dbar (X k) (Y k) (fun y => b.chartMetricGradient f i y j) z‖^2 ≤
      (b.metric i z k k).re * ((b.metric i z)⁻¹ j j).re * b.pureHessian f (a.e i z) := by
  have hx := (a.e i).map_source hi
  let g := b.fromNormal b (a.e i z) i
  let U := (b.frame b (a.e i z)).raised (b.pull b f (a.e i z))
  have dg : ContDiffAt ℂ 2 g 0 := (b.fromNormal_smooth b hx).of_le (by norm_num)
  have du : DifferentiableAt ℝ U 0 :=
    (b.frame b _).differentiableAt_raised (b.smooth_pull b (by norm_num) hf _)
  have ez : g 0 = z := b.fromNormal_at b hi
  have dv : DifferentiableAt ℝ (b.chartMetricGradient f i) (g 0) := by
    rw [ez]
    exact (b.contDiffAt_chartMetricGradient hf hi).differentiableAt one_ne_zero
  obtain ⟨unit,frame⟩ := b.normal_identity hi
  have e := dbarMatrix_pushforward dg unit du dv (b.chartMetricGradient_fromNormal hf hx)
  rw [ez] at e
  change ‖dbarMatrix (b.chartMetricGradient f i) z k j‖^2 ≤ _
  rw [e, ← b.normal_dbar_energy hf]
  exact frame_dbar_bound unit frame _ k j

theorem dbarMass_chartMetricGradient (hi : z ∈ (a.e i).source) (j : ι) :
    dbarMass (fun y => b.chartMetricGradient f i y j) z ≤
      (b.metric i z).trace.re * ((b.metric i z)⁻¹ j j).re * b.pureHessian f (a.e i z) := by
  rw [Matrix.trace, Complex.re_sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ => b.dbar_chartMetricGradient_component_sq hf hi k j

end Kahler.ComplexCover.Potential
