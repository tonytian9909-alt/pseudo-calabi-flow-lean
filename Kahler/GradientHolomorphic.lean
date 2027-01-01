module

public import Kahler.NormalGradient
public import Kahler.MetricGradient
import Mathlib.Tactic.NormNum

/-! # Holomorphic gradients and the Lichnerowicz kernel

Gradients transform by the differential of each holomorphic chart
change. Transfer the Cauchy–Riemann equations from a normal chart
at one point to any fixed chart through that point, using only germs.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Filter Matrix ComplexCoordinates ComplexHessian MatrixCalculus
open PotentialChart (complexify smooth_complexify)
open scoped Topology Matrix.Norms.Operator ComplexOrder ComplexConjugate

section Transport
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g U V : E → E} {p : E} (c : LocalBiholomorphism g p)
include c

/-- The vector components change by the tangent map of the chart.
Complex differentiability of the field is independent of this chart. -/
theorem LocalBiholomorphism.differentiableAt_vector_iff
    (he : ∀ᶠ z in 𝓝 p, fderiv ℂ g z (U z) = V (g z)) :
    DifferentiableAt ℂ U p ↔ DifferentiableAt ℂ V (g p) := by
  have dg := c.smooth_at.differentiableAt (by norm_num)
  have di := c.inverse_at.differentiableAt (by norm_num)
  have df {f : E → E} {x : E} (h : ContDiffAt ℂ 4 f x) :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  constructor
  · intro hu
    have h := (df c.smooth_at).clm_apply hu
    rw [← c.left_at] at h
    apply (h.comp _ di).congr_of_eventuallyEq
    have tend : Tendsto c.chart.symm (𝓝 (g p)) (𝓝 p) := by
      simpa only [c.left_at] using di.continuousAt.tendsto
    filter_upwards [tend.eventually he, c.right_germ] with y hy e
    exact (congrArg V e.symm).trans hy.symm
  · intro hv
    apply (((df c.inverse_at).clm_apply hv).comp _ dg).congr_of_eventuallyEq
    filter_upwards [he, c.smooth_at.eventually (by simp),
      dg.continuousAt.eventually (c.inverse_at.eventually (by simp)),
      c.left_germ.eventuallyEq_nhds] with z hz fg fi hl
    change U z = fderiv ℂ c.chart.symm (g z) (V (g z))
    rw [← hz, ← ContinuousLinearMap.comp_apply, ← fderiv_comp _ (fi.differentiableAt (by norm_num))
      (fg.differentiableAt (by norm_num)), hl.fderiv_eq]
    simp

end Transport

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "W" => (ι → ℂ)

theorem ComplexCoordinates.raised_gradient_change {g : W → W} {z : W}
    {G H : Matrix ι ι ℂ} {v w : W} (dg : DifferentiableAt ℂ g z)
    (unit : IsUnit (jac g z).det)
    (metric : H = jac g z * G * (jac g z)ᴴ) (covector : w = jac g z *ᵥ v) :
    fderiv ℂ g z (star (H⁻¹ *ᵥ w)) = star (G⁻¹ *ᵥ v) := by
  have e (u : W) : fderiv ℂ g z u = u ᵥ* jac g z := by
    funext j
    conv_lhs => rw [expand u]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.vecMul, dotProduct, jac_apply dg]
  rw [e, covector, metric]
  apply star_injective
  rw [star_vecMul, star_star, star_star, mulVec_mulVec, mulVec_mulVec, inv_congruence unit]

namespace ComplexCover.Potential
variable {κ M : Type*} [TopologicalSpace M] {a : ComplexCover ι κ M}
  (b : a.Potential) {f : M → ℝ} {i j : κ} {z : ι → ℂ}

def chartMetricGradient (f : M → ℝ) (i : κ) (y : W) :=
  metricGradient (realMetricForm (b.metric i y)) (fderiv ℝ (f ∘ a.e i) y)

variable (hf : a.Twice f)
include hf

theorem chartMetricGradient_eq (hi : z ∈ (a.e i).source) :
    b.chartMetricGradient f i z =
      star ((b.metric i z)⁻¹ *ᵥ ScalarHessian.grad X Y (complexify (f ∘ a.e i)) z) := by
  apply metricGradient_eq (realMetricForm_pos (show (b.metric i z).PosDef from b.positive i z hi))
  intro v
  rw [realMetricForm_apply, fderiv_real_apply
    (((hf i).contDiffAt ((a.e i).open_source.mem_nhds hi)).differentiableAt (by norm_num)),
    star_star, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
      (b.metric_det_pos hi).ne'), one_mulVec]

theorem chartMetricGradient_transition (hi : z ∈ (a.e i).source)
    (hj : a.e i z ∈ (a.e j).target) :
    fderiv ℂ (a.tr i j) z (b.chartMetricGradient f i z) =
      b.chartMetricGradient f j (a.tr i j z) := by
  have tr : ContDiffAt ℂ 4 (a.tr i j) z := a.transition i j z hi hj
  rw [b.chartMetricGradient_eq hf hi, b.chartMetricGradient_eq hf (a.tr_mem hj)]
  apply raised_gradient_change (tr.differentiableAt (by norm_num)) (a.tr_unit hi hj)
    (b.congruence hi hj)
  have e : complexify (f ∘ a.e i) =ᶠ[𝓝 z] complexify (f ∘ a.e j) ∘ a.tr i j :=
    (a.tr_local hi hj).mono fun _ hz => congrArg (complexify f) hz.symm
  rw [ScalarHessian.grad_congr X Y e]
  exact (hol (tr.of_le (by norm_num))).gradient (((smooth_complexify (hf j)).contDiffAt
    ((a.e j).open_source.mem_nhds (a.tr_mem hj))).differentiableAt (by norm_num))

/-- The frame is held fixed while differentiating the field near its center. -/
theorem chartMetricGradient_frame (x : M) :
    let s := b.frame b x
    let g := (b.coordinates b x).map
    ∀ᶠ y in 𝓝 (0 : W), fderiv ℂ g y (s.raised (b.pull b f x) y) =
      b.chartMetricGradient f (a.index x) (g y) := by
  have hf₁ i := (hf i).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  intro s g
  filter_upwards [b.frame_metric_germ b x, b.frame_gradient_germ b hf₁ x,
    (b.coordinates b x).coord.smooth_at.eventually (by simp), b.param_mem b x] with y hm hc hy hmem
  rw [b.chartMetricGradient_eq hf hmem]
  exact raised_gradient_change (hy.differentiableAt (by norm_num)) hm.1 hm.2.2 hc

theorem pureHessian_eq_zero_iff_at (hi : z ∈ (a.e i).source) :
    b.pureHessian f (a.e i z) = 0 ↔ DifferentiableAt ℂ (b.chartMetricGradient f i) z := by
  let x := a.e i z
  let s := b.frame b x
  let c := b.coordinates b x
  let j := a.index x
  have h : b.pureHessian f x = 0 ↔ DifferentiableAt ℂ (b.chartMetricGradient f j) (a.point x) := by
    have one : s.pureEnergy (b.pull b f x) = 0 ↔
        DifferentiableAt ℂ (s.raised (b.pull b f x)) 0 :=
      NormalPair.pureEnergy_zero_iff_differentiable (s := s) rfl rfl
        (b.smooth_pull b (by norm_num) hf x)
    rw [← c.center]
    exact one.trans (c.coord.differentiableAt_vector_iff
      (U := s.raised (b.pull b f x)) (V := b.chartMetricGradient f j)
      (b.chartMetricGradient_frame hf x))
  let tr : LocalBiholomorphism (a.tr i j) z :=
    localBiholomorphism (a.transition _ _ _ hi (a.mem x)) (a.tr_unit hi (a.mem x))
  refine h.trans (tr.differentiableAt_vector_iff
    (U := b.chartMetricGradient f i) (V := b.chartMetricGradient f j) ?_).symm
  filter_upwards [(a.e i).open_source.mem_nhds hi,
    ((a.e i).continuousAt hi).eventually ((a.e j).open_target.mem_nhds (a.mem x))] with y hy hj
  exact b.chartMetricGradient_transition hf hy hj

theorem chartMetricGradient_holomorphic (zero : ∀ x, b.pureHessian f x = 0) (i : κ) :
    DifferentiableOn ℂ (b.chartMetricGradient f i) (a.e i).source :=
  fun _ hi => ((b.pureHessian_eq_zero_iff_at hf hi).mp (zero _)).differentiableWithinAt

omit hf in
theorem lichnerowiczEnergy_zero_iff_holomorphic [Fintype κ] [MeasurableSpace M]
    [BorelSpace M] [CompactSpace M] [Nonempty M]
    (ν : MeasureTheory.Measure (ι → ℂ)) [ν.IsAddHaarMeasure] (v : a.Test4) :
    b.lichnerowiczEnergy ν v.val = 0 ↔
      ∀ i, DifferentiableOn ℂ (b.chartMetricGradient v.val i) (a.e i).source := by
  rw [b.lichnerowiczEnergy_eq_zero_iff]
  refine ⟨b.chartMetricGradient_holomorphic (Test4.twice v), fun h x => ?_⟩
  have p := a.point_mem x
  have eq := (b.pureHessian_eq_zero_iff_at (Test4.twice v) p).mpr
    ((h _).differentiableAt ((a.e _).open_source.mem_nhds p))
  rwa [a.point_eq] at eq

end ComplexCover.Potential
end Kahler
