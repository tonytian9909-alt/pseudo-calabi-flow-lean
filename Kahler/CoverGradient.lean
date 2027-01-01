module

public import Kahler.CoverTrace
public import Kahler.MixedGradient
import Mathlib.Tactic.NormNum

/-! # Gradient norms on a complex coordinate cover

The covector ∂f and the metric transform by the same row Jacobian.
Contracting the corresponding rank-one tensor with the actual inverse
metric gives a scalar even when the normal frames vary discontinuously.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Filter ComplexCoordinates ComplexHessian MatrixCalculus Matrix
open ScalarHessian (grad)
open PotentialChart (complexify smooth_complexify)
open scoped Matrix.Norms.Operator Topology ComplexOrder ComplexConjugate RealInnerProductSpace

variable {ι : Type*} [Fintype ι]

theorem MixedGradient.tensor_mulVec (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    tensor (A *ᵥ v) = A * tensor v * Aᴴ := by
  change vecMulVec (A *ᵥ v) (star (A *ᵥ v)) = A * vecMulVec v (star v) * Aᴴ
  rw [star_mulVec, mul_vecMulVec, vecMulVec_mul]

/-- The tensor convention agrees with the inverse-metric trace, even
for an arbitrary complex covector and a non-diagonal change. -/
theorem MixedGradient.norm_change [DecidableEq ι] {A G G' : Matrix ι ι ℂ} {v v' : ι → ℂ}
    (ha : IsUnit A.det) (hg : G' = A * G * Aᴴ) (hv : v' = A *ᵥ v) :
    (tensor v' * G'⁻¹).trace = (tensor v * G⁻¹).trace := by
  rw [trace_mul_comm, trace_mul_comm (tensor v)]
  exact relative_trace_change ha hg (by rw [hv, tensor_mulVec])

theorem MixedGradient.norm_weights [DecidableEq ι] (w : ι → ℝ) (v : ι → ℂ) :
    (tensor v * weights w).trace.re = Wedge.metric w v v := by
  rw [trace_mul_comm]
  simp only [Matrix.trace, Complex.re_sum, Matrix.diag_apply, weights, diagonal_mul,
    tensor, Matrix.of_apply, Complex.re_ofReal_mul, Complex.mul_conj', ← Complex.ofReal_pow,
    Complex.ofReal_re, Wedge.metric, real_inner_self_eq_norm_sq]

section Germs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P Q : E → ℂ} {z : E}

omit [Fintype ι] in
theorem ScalarHessian.grad_congr (U V : ι → E) (h : P =ᶠ[𝓝 z] Q) :
    grad U V P z = grad U V Q z :=
  funext fun i => dz_congr (U i) (V i) h

theorem NormalPair.normSq_congr [DecidableEq ι] (s : NormalPair ι E) (h : P =ᶠ[𝓝 z] Q) :
    s.normSq P =ᶠ[𝓝 z] s.normSq Q := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  change (MixedGradient.tensor (grad s.X s.Y P y) * s.inverseBase y).trace =
    (MixedGradient.tensor (grad s.X s.Y Q y) * s.inverseBase y).trace
  rw [ScalarHessian.grad_congr _ _ hy]

end Germs

namespace ComplexCover.Potential
variable {κ M : Type*} [DecidableEq ι] [TopologicalSpace M] {a : ComplexCover ι κ M}
  (b u : a.Potential) {i j : κ} {y : ι → ℂ} {f : M → ℝ}

/-- Local representative in the fixed normal coordinates centred at x. -/
abbrev pull (f : M → ℝ) (x : M) := complexify (f ∘ b.param u x)

/-- Trace of ∂f ⊗ (∂f)ᴴ against the inverse of the original chart metric. -/
def chartNormSq (f : M → ℝ) (i : κ) (y : ι → ℂ) : ℂ :=
  (MixedGradient.tensor (grad X Y (complexify (f ∘ a.e i)) y) * (b.metric i y)⁻¹).trace

section
variable (hf : ∀ i, ContDiffOn ℝ 1 (f ∘ a.e i) (a.e i).source)

include hf

theorem frame_gradient_germ (x : M) :
    ∀ᶠ z in 𝓝 0, let c := b.coordinates u x
      grad X Y (b.pull u f x) z =
      jac c.map z *ᵥ grad X Y (complexify (f ∘ a.e (a.index x))) (c.map z) := by
  let c := b.coordinates u x
  filter_upwards [c.coord.smooth_at.eventually (by simp), b.param_mem u x] with z hz hm
  have d := ((smooth_complexify (hf (a.index x))).contDiffAt
    ((a.e _).open_source.mem_nhds hm)).differentiableAt one_ne_zero
  exact (hol (hz.of_le (by norm_num))).gradient d

theorem frame_normSq_metric (x : M) :
    (b.frame u x).normSq (b.pull u f x) =ᶠ[𝓝 0]
      b.chartNormSq f (a.index x) ∘ (b.coordinates u x).map := by
  filter_upwards [b.frame_metric_germ u x, b.frame_gradient_germ u hf x] with z hm hd
  exact MixedGradient.norm_change hm.1 hm.2.2 hd

omit hf in
theorem chartNormSq_transition (hi : y ∈ (a.e i).source) (hj : a.e i y ∈ (a.e j).target)
    (df : DifferentiableAt ℝ (complexify (f ∘ a.e j)) (a.tr i j y)) :
    b.chartNormSq f i y = b.chartNormSq f j (a.tr i j y) := by
  have he : complexify (f ∘ a.e i) =ᶠ[𝓝 y] complexify (f ∘ a.e j) ∘ a.tr i j :=
    (a.tr_local hi hj).mono fun _ hz => congrArg (complexify f) hz.symm
  apply MixedGradient.norm_change (a.tr_unit hi hj) (b.congruence hi hj)
  have h : ContDiffAt ℂ 2 (a.tr i j) y := (a.transition i j _ hi hj).of_le (by norm_num)
  exact (funext fun k => dz_congr (X k) (Y k) he).trans ((hol h).gradient df)

theorem frame_normSq_chart (hi : y ∈ (a.e i).source) :
    (b.frame u (a.e i y)).normSq (b.pull u f (a.e i y)) 0 = b.chartNormSq f i y := by
  let x := a.e i y
  have hj := a.mem x
  have d := ((smooth_complexify (hf (a.index x))).contDiffAt
    ((a.e _).open_source.mem_nhds (a.tr_mem hj))).differentiableAt one_ne_zero
  rw [(b.frame_normSq_metric u hf x).eq_of_nhds, Function.comp_apply, (b.coordinates u x).center]
  exact (b.chartNormSq_transition hi hj d).symm

/-- The inverse of the second metric in the swapped frame supplies the
diagonal weights for the original background gradient. -/
theorem frame_normSq_swap (x : M) :
    ((b.frame u x).normSq (b.pull u f x) 0).re =
      Wedge.metric (u.frame b x).w (grad X Y (u.pull b f x) 0) (grad X Y (u.pull b f x) 0) := by
  obtain ⟨ha, hg, _⟩ := (u.frame_metric_germ b x).self_of_nhds
  have h := MixedGradient.norm_change ha hg (u.frame_gradient_germ b hf x).self_of_nhds
  rw [(b.frame_normSq_metric u hf x).eq_of_nhds, Function.comp_apply, (b.coordinates u x).center,
    ← (u.coordinates b x).center, chartNormSq, ← h]
  have inv : ((u.frame b x).g 0)⁻¹ = weights (u.frame b x).w := (u.frame b x).inv_g
  rw [inv, MixedGradient.norm_weights]

/-- Scalar representatives need agree with the pullbacks only as germs.
This covers local expressions such as log-volume ratios. -/
theorem frame_normSq_swap_of_germ (x : M) {P Q : (ι → ℂ) → ℂ}
    (hp : P =ᶠ[𝓝 0] b.pull u f x) (hq : Q =ᶠ[𝓝 0] u.pull b f x) :
    ((b.frame u x).normSq P 0).re =
      Wedge.metric (u.frame b x).w (grad X Y Q 0) (grad X Y Q 0) := by
  rw [((b.frame u x).normSq_congr hp).eq_of_nhds, ScalarHessian.grad_congr X Y hq]
  exact b.frame_normSq_swap u hf x

/-- Equality of germs allows differentiating a gradient norm with the
frame held fixed. No regularity of the choice of eigenvectors enters. -/
theorem frame_normSq (x : M) :
    (b.frame u x).normSq (b.pull u f x) =ᶠ[𝓝 0]
      complexify ((fun z => ((b.frame u z).normSq (b.pull u f z) 0).re) ∘ b.param u x) := by
  filter_upwards [b.frame_normSq_metric u hf x, b.param_mem u x] with z h hm
  have he : (b.frame u x).normSq (b.pull u f x) z =
      (b.frame u (b.param u x z)).normSq (b.pull u f (b.param u x z)) 0 :=
    h.trans (b.frame_normSq_chart u hf hm).symm
  exact he.trans (Complex.conj_eq_iff_re.mp
    ((b.frame u (b.param u x z)).real_normSq (b.pull u f (b.param u x z))).self_of_nhds).symm

end

/-- A scalar with m+1 derivatives gives an m-times differentiable
gradient norm up to the C² regularity of the metric. -/
theorem frame_normSq_regularity {m n : WithTop ℕ∞} (hm : m ≤ 2) (hn : m + 1 ≤ n)
    (hf : ∀ i, ContDiffOn ℝ n (f ∘ a.e i) (a.e i).source) (i : κ) :
    ContDiffOn ℝ m ((fun z => ((b.frame u z).normSq (b.pull u f z) 0).re) ∘ a.e i)
      (a.e i).source := by
  intro y hy
  have hf₁ (j : κ) := (hf j).of_le (show 1 ≤ n from le_add_self.trans hn)
  have d := (smooth_complexify (hf i)).contDiffAt ((a.e i).open_source.mem_nhds hy)
  have dg (k : ι) := contDiff_dz (X k) (Y k) d hn
  have dt : ContDiffAt ℝ m
      (fun z => MixedGradient.tensor (grad X Y (complexify (f ∘ a.e i)) z)) y :=
    contDiffAt_entries.mpr fun k l =>
      (dg k).mul (Complex.conjCLE.contDiff.contDiffAt.comp y (dg l))
  have hg : ContDiffAt ℝ 2 (b.metric i) y := contDiff_gram X Y (b.smooth_at hy) (by norm_num)
  have di := contDiff_inv (hg.of_le hm) (isUnit_iff_ne_zero.mpr (b.positive i y hy).det_pos.ne')
  have t : ContDiffAt ℝ m (b.chartNormSq f i) y :=
    (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap.contDiff.contDiffAt.comp y (dt.mul di)
  refine ((Complex.reCLM.contDiff.contDiffAt.comp y t).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(a.e i).open_source.mem_nhds hy] with z hz
  exact congrArg Complex.re (b.frame_normSq_chart u hf₁ hz)

theorem continuous_frame_normSq (hf : ∀ i, ContDiffOn ℝ 1 (f ∘ a.e i) (a.e i).source) :
    Continuous (fun z => ((b.frame u z).normSq (b.pull u f z) 0).re) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨i, hi⟩ := a.covers x
  apply ((a.e i).continuousAt_iff_continuousAt_comp_right hi).mpr
  exact (b.frame_normSq_regularity u (m := 0) (by norm_num) (by norm_num) hf i).continuousOn
    |>.continuousAt ((a.e i).open_source.mem_nhds ((a.e i).map_target hi))

theorem smooth_frame_normSq (hf : ∀ i, ContDiffOn ℝ 3 (f ∘ a.e i) (a.e i).source) (i : κ) :
    ContDiffOn ℝ 2 ((fun z => ((b.frame u z).normSq (b.pull u f z) 0).re) ∘ a.e i)
      (a.e i).source :=
  b.frame_normSq_regularity u le_rfl (by norm_num) hf i

end ComplexCover.Potential
end Kahler
