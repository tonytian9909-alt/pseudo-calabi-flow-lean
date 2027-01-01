module

public import Kahler.CoverScalar
public import Kahler.CoverSegment
public import Kahler.ForwardTrace
import Mathlib.Tactic.NormNum

/-! # Evaluating a varying metric in frozen normal coordinates

At x choose coordinates normal for u and diagonal for b. For any other
potential v use exactly this map, keeping its entire Jacobian on the
neighbourhood. The metric of v is generally not the identity at the
centre. The moving inverse in the gradient norm must therefore be retained.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open ComplexCoordinates ComplexHessian MatrixCalculus Filter
open ScalarHessian (grad)
open scoped Matrix Topology ComplexOrder Matrix.Norms.Operator

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M}

section Moving
variable (u b v : a.Potential) {f : M → ℝ}

/-- Only the local potential varies. The centre, map and original chart
are those of the pair (u,b). -/
def frozen (x : M) := v.localPotential (a.index x) ∘ (u.coordinates b x).map

theorem frozen_self (x : M) : u.frozen b u x = (u.frame b x).b := rfl

theorem frozen_reference (x : M) : u.frozen b b x = (u.frame b x).u := rfl

theorem smooth_frozen (x : M) : ContDiffAt ℝ 4 (u.frozen b v x) 0 :=
  (u.coordinates b x).smooth_pull (v.smooth_at (a.point_mem x))

theorem frozen_metric_germ (x : M) :
    ∀ᶠ z in 𝓝 0, let c := u.coordinates b x
      gram X Y (u.frozen b v x) z =
        jac c.map z * v.metric (a.index x) (c.map z) * (jac c.map z)ᴴ :=
  gram_pullback_germ (b := v.localPotential (a.index x))
    ((u.coordinates b x).coord.smooth_at.of_le (by norm_num))
    ((v.smooth_at (u.param_mem b x).self_of_nhds).of_le (by norm_num))

/-- Evaluate two arbitrary potentials in the same chart. Both Jacobian
factors cancel, independently of which metric the chart normalizes. -/
theorem frozen_ratio (w : a.Potential) (x : M) :
    logDet (gram X Y (u.frozen b v x)) - logDet (gram X Y (u.frozen b w x)) =ᶠ[𝓝 0]
      u.pull b (w.ratio v) x := by
  filter_upwards [u.frozen_metric_germ b v x, u.frozen_metric_germ b w x,
    u.frame_metric_germ b x, u.param_mem b x] with z hv hw h hm
  let c := u.coordinates b x
  let m : RealFlux.MetricChange (v.metric (a.index x) (c.map z))
      (w.metric (a.index x) (c.map z)) (gram X Y (u.frozen b v x) z)
      (gram X Y (u.frozen b w x) z) := ⟨jac c.map z, h.1, hv, hw⟩
  exact (logDet_sub_change m (isUnit_iff_ne_zero.mpr (v.metric_det_pos hm).ne')
    (isUnit_iff_ne_zero.mpr (w.metric_det_pos hm).ne')).trans (w.ofReal_ratio v hm).symm

theorem frozen_log (x : M) :
    logDet (gram X Y (u.frozen b v x)) - logDet (u.frame b x).g =ᶠ[𝓝 0]
      u.pull b (b.ratio v) x :=
  u.frozen_ratio b v b x

theorem frozen_log_center (x : M) :
    logDet (gram X Y (u.frozen b v x)) 0 - logDet (u.frame b x).g 0 = (b.ratio v x : ℂ) :=
  (u.frozen_log b v x).eq_of_nhds.trans (u.pull_center b _ x)

/-- Contract the fixed-coordinate covector with the inverse of v, then
compare with its evaluation in a chart normal for v. -/
theorem frozen_norm_germ (hf : ∀ i, ContDiffOn ℝ 1 (f ∘ a.e i) (a.e i).source) (x : M) :
    (fun z => ((u.frame b x).gradientTensor (u.pull b f x) z *
      (gram X Y (u.frozen b v x) z)⁻¹).trace) =ᶠ[𝓝 0]
      (fun y => (v.frame b y).normSq (v.pull b f y) 0) ∘ u.param b x := by
  filter_upwards [u.frozen_metric_germ b v x, u.frame_metric_germ b x,
    u.frame_gradient_germ b hf x, u.param_mem b x] with z hv h hd hm
  exact (MixedGradient.norm_change h.1 hv hd).trans (v.frame_normSq_chart b hf hm).symm

theorem frozen_norm (hf : ∀ i, ContDiffOn ℝ 1 (f ∘ a.e i) (a.e i).source) (x : M) :
    ((u.frame b x).gradientTensor (u.pull b f x) 0 *
      (gram X Y (u.frozen b v x) 0)⁻¹).trace.re =
      ((v.frame b x).normSq (v.pull b f x) 0).re := by
  have e := (u.frozen_norm_germ b v hf x).eq_of_nhds
  rw [Function.comp_apply, u.param_center b x] at e
  exact congrArg Complex.re e

/-- Use any local expressions for the same scalar, in the old and new
charts respectively. Only their germs at the centres matter. -/
theorem frozen_norm_of_germ (hf : ∀ i, ContDiffOn ℝ 1 (f ∘ a.e i) (a.e i).source)
    (x : M) {P Q : (ι → ℂ) → ℂ}
    (hp : P =ᶠ[𝓝 0] u.pull b f x) (hq : Q =ᶠ[𝓝 0] v.pull b f x) :
    ((u.frame b x).gradientTensor P 0 * (gram X Y (u.frozen b v x) 0)⁻¹).trace.re =
      ((v.frame b x).normSq Q 0).re := by
  change (MixedGradient.tensor (grad X Y P 0) * _).trace.re = _
  rw [ScalarHessian.grad_congr X Y hp, ((v.frame b x).normSq_congr hq).eq_of_nhds]
  exact u.frozen_norm b v hf x

end Moving

variable (b u v : a.Potential) {φ : M → ℝ}

theorem frozen_logRatio (x : M) :
    logDet (gram X Y (b.frozen u v x)) - logDet (b.frame u x).g₀ =ᶠ[𝓝 0]
      b.pull u (b.ratio v) x :=
  b.frozen_ratio u v b x

/-- The forward trace is the inverse trace with the two metrics exchanged. -/
theorem frozen_forward (x : M) :
    (b.frame u x).complexLap (b.frozen u v x) =ᶠ[𝓝 0]
      b.pull u (fun y => Wedge.trace (b.frame v y).a) x := by
  filter_upwards [b.frozen_metric_germ u v x, b.frame_metric_germ u x, b.param_mem u x]
    with z hv h hm
  let y := b.param u x z
  have e : (b.frame u x).complexLap (b.frozen u v x) z = (v.frame b y).T 0 := by
    rw [NormalPair.complexLap, NormalPair.traceBase, Matrix.trace_mul_comm]
    exact (relative_trace_change h.1 h.2.2 hv).trans (v.frame_T_chart b hm).symm
  change _ = (Wedge.trace (b.frame v y).a : ℂ)
  rw [e, ← v.frame_T_swap b y]
  exact (Complex.conj_eq_iff_re.mp (v.frame b y).real_T.self_of_nhds).symm

variable {b v} in
theorem Represents.frozen_phi (h : b.Represents v φ) (x : M) :
    (fun z => b.frozen u v x z - (b.frame u x).b z) =ᶠ[𝓝 0] b.pull u φ x := by
  filter_upwards [b.param_mem u x] with z hz
  exact (Complex.ofReal_sub _ _).symm.trans (congrArg Complex.ofReal (h _ _ hz))

variable {b v} in
theorem Represents.frozen_gradient (h : b.Represents v φ) (x : M) :
    (b.frame u x).normSq (fun z => b.frozen u v x z - (b.frame u x).b z) 0 =
      (b.frame v x).normSq (b.frame v x).phi 0 := by
  have d (i : κ) := (h.smooth i).of_le (show (1 : WithTop ℕ∞) ≤ 4 by norm_num)
  rw [((b.frame u x).normSq_congr (h.frozen_phi u x)).eq_of_nhds,
    ((b.frame v x).normSq_congr (h.phi x)).eq_of_nhds,
    (b.frame_normSq_metric u d x).eq_of_nhds, (b.frame_normSq_metric v d x).eq_of_nhds,
    Function.comp_apply, Function.comp_apply, (b.coordinates u x).center,
    (b.coordinates v x).center]

end Kahler.ComplexCover.Potential
