module

public import Kahler.CoverGradient
public import Kahler.GradientChain
public import Kahler.ReferenceAtlas

/-! # Gradient length for one chart metric

The length is defined before choosing an auxiliary metric or diagonal
frame. The comparison with a frame holds on the full function space:
a local coordinate isomorphism preserves failure of differentiability,
where Lean's Fréchet derivative is zero.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Filter ComplexCoordinates ComplexHessian MatrixCalculus
open ScalarHessian (grad)
open PotentialChart (complexify)
open scoped Matrix Topology

variable {ι : Type*}

theorem ScalarHessian.grad_zero_of_not_differentiableAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (U V : ι → E) {f : E → ℂ} {p : E}
    (hf : ¬ DifferentiableAt ℝ f p) : grad U V f p = 0 := by
  funext i
  simp [grad, dz, fderiv_zero_of_not_differentiableAt hf]

variable [Fintype ι] [DecidableEq ι]

/-- Unlike pullback by an arbitrary smooth map, a local biholomorphism
gives a transformation law even without a differentiability assumption on f. -/
theorem LocalBiholomorphism.gradient {g : (ι → ℂ) → ι → ℂ} {p : ι → ℂ}
    (c : LocalBiholomorphism g p) (f : (ι → ℂ) → ℂ) :
    grad X Y (f ∘ g) p = jac g p *ᵥ grad X Y f (g p) := by
  by_cases h : DifferentiableAt ℝ f (g p)
  · exact (hol (c.smooth_at.of_le (by norm_num))).gradient h
  have hg : ¬ DifferentiableAt ℝ (f ∘ g) p := by
    intro d
    have d' : DifferentiableAt ℝ (f ∘ g) (c.chart.symm (g p)) := c.left_at.symm ▸ d
    apply h
    exact (d'.comp (g p) ((c.inverse_at.restrict_scalars ℝ).differentiableAt
      (by norm_num))).congr_of_eventuallyEq (germ_inverse c EventuallyEq.rfl)
  rw [ScalarHessian.grad_zero_of_not_differentiableAt X Y hg,
    ScalarHessian.grad_zero_of_not_differentiableAt X Y h, Matrix.mulVec_zero]

namespace ComplexCover.Potential
variable {κ M : Type*} [TopologicalSpace M] {a : ComplexCover ι κ M} (b u : a.Potential)

/-- The norm of ∂f in the inverse metric of b. -/
def length (f : M → ℝ) (x : M) : ℝ :=
  Real.sqrt (b.chartNormSq f (a.index x) (a.point x)).re

theorem length_nonneg (f : M → ℝ) (x : M) : 0 ≤ b.length f x := Real.sqrt_nonneg _

theorem continuous_length {f : M → ℝ}
    (hf : ∀ i, ContDiffOn ℝ 1 (f ∘ a.e i) (a.e i).source) : Continuous (b.length f) := by
  refine (b.continuous_frame_normSq b hf).sqrt.congr fun x => ?_
  simp only [length, (b.frame_normSq_metric b hf x).eq_of_nhds, Function.comp_apply,
    (b.coordinates b x).center]

theorem length_chart (f : M → ℝ) {i : κ} {y : ι → ℂ} (hy : y ∈ (a.e i).source) :
    b.length f (a.e i y) = Real.sqrt (b.chartNormSq f i y).re := by
  let j := a.index (a.e i y)
  have hj : a.e i y ∈ (a.e j).target := a.mem _
  let c := localBiholomorphism (show ContDiffAt ℂ 4 (a.tr i j) y from a.transition i j y hy hj)
    (a.tr_unit hy hj)
  have e : complexify (f ∘ a.e i) =ᶠ[𝓝 y] complexify (f ∘ a.e j) ∘ a.tr i j :=
    (a.tr_local hy hj).mono fun _ h => congrArg (complexify f) h.symm
  have h := MixedGradient.norm_change (a.tr_unit hy hj) (b.congruence hy hj)
    ((ScalarHessian.grad_congr X Y e).trans (c.gradient _))
  exact congrArg (fun z : ℂ => Real.sqrt z.re) h.symm

private theorem length_frame (v : a.Potential) (s : M → NormalPair ι (ι → ℂ))
    (h : ∀ x, let c := b.coordinates u x
      let A := jac c.map 0
      (s x).g (s x).x = A * v.metric (a.index x) (c.map 0) * Aᴴ) :
    v.length = MovingSlice.frameLength (b.param u) (fun _ => 0)
      (fun x => (b.frame u x).X) (fun x => (b.frame u x).Y) (fun x => (s x).w) := by
  funext f x
  have d := (b.coordinates u x).coord.gradient (complexify (f ∘ a.e (a.index x)))
  have e := MixedGradient.norm_change (b.frame_metric_germ u x).self_of_nhds.1 (h x) d
  rw [length, ← (b.coordinates u x).center, chartNormSq, ← e,
    (s x).inv_g, MixedGradient.norm_weights]
  rfl

theorem length_moving :
    u.length = MovingSlice.frameLength (b.param u) (fun _ => 0)
      (fun x => (b.frame u x).X) (fun x => (b.frame u x).Y) (fun x => (b.frame u x).w) :=
  b.length_frame u u (b.frame u) fun x => (b.frame_metric_germ u x).self_of_nhds.2.1

theorem length_reference :
    b.length = MovingSlice.frameLength (b.param u) (fun _ => 0)
      (fun x => (b.frame u x).X) (fun x => (b.frame u x).Y)
      (fun x => (b.frame u x).reference.w) :=
  b.length_frame u b (fun x => (b.frame u x).reference) fun x =>
    (b.frame_metric_germ u x).self_of_nhds.2.2

end ComplexCover.Potential
end Kahler
