module

public import Kahler.CoverTrace
public import Kahler.CoverRatio
public import Kahler.ForwardTrace
public import Kahler.JacobianGauge
import Mathlib.Tactic.NormNum

/-! # The Ricci form in opposite normal frames

The Jacobian term in the logarithm of the determinant has vanishing
mixed Hessian. Thus a single congruence transports both metrics and
the Ricci tensor, preserving relative traces and both form bounds.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Filter Matrix ComplexCoordinates ComplexHessian MatrixCalculus
open scoped Topology ComplexOrder Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Relate two pullbacks of the same form. Only the second frame has
to be invertible. -/
theorem MatrixCalculus.congruence_via {A B D P Q : Matrix ι ι ℂ}
    (hb : IsUnit B.det) (hp : P = A * D * Aᴴ) (hq : Q = B * D * Bᴴ) :
    P = A * B⁻¹ * Q * (A * B⁻¹)ᴴ := by
  have h : A * B⁻¹ * B = A := by rw [mul_assoc, nonsing_inv_mul B hb, mul_one]
  rw [hp, hq, ← mul_assoc, ← mul_assoc, h, mul_assoc (A * D), ← conjTranspose_mul, h]

/-- Two-sided bounds on a form give the same diagonal bound in any
frame normalizing its reference metric. No dimension factor enters. -/
theorem MatrixCalculus.abs_diag_of_form_bounds {A G R B : Matrix ι ι ℂ} {C : ℝ}
    (hg : A * G * Aᴴ = 1) (hb : B = A * R * Aᴴ)
    (hl : (R + (C : ℂ) • G).PosSemidef) (hu : ((C : ℂ) • G - R).PosSemidef) (i : ι) :
    |(B i i).re| ≤ C := by
  have l := hl.mul_mul_conjTranspose_same A
  have h := hu.mul_mul_conjTranspose_same A
  rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, hg, ← hb] at l
  rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, hg, ← hb] at h
  have lo := (Complex.nonneg_iff.mp (l.diag_nonneg (i := i))).1
  have hi := (Complex.nonneg_iff.mp (h.diag_nonneg (i := i))).1
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, Complex.add_re, Complex.sub_re, Complex.ofReal_re] at lo hi
  exact abs_le.mpr ⟨neg_le_iff_add_nonneg.mpr lo, sub_nonneg.mp hi⟩

/-- Covariance of the Ricci form under a holomorphic change of coordinates.
The positive Jacobian factor contributes a real logarithm. -/
theorem ComplexCoordinates.ricci_pullback {f : (ι → ℂ) → ι → ℂ} {z : ι → ℂ}
    {g h : (ι → ℂ) → Matrix ι ι ℂ} (hf : ContDiffAt ℂ 3 f z)
    (hg : ContDiffAt ℝ 2 (logDet g) (f z)) (hh : ContDiffAt ℝ 2 (logDet h) z)
    (he : ∀ᶠ y in 𝓝 z, IsUnit (jac f y).det ∧ (g (f y)).det ≠ 0 ∧
      h y = jac f y * g (f y) * (jac f y)ᴴ) :
    -gram X Y (logDet h) z =
      jac f z * (-gram X Y (logDet g) (f z)) * (jac f z)ᴴ := by
  have e : logDet h - logDet g ∘ f =ᶠ[𝓝 z]
      (fun y => (Real.log (‖(jac f y).det‖ ^ 2) : ℂ)) := by
    filter_upwards [he] with y hy
    have hp := sq_pos_of_pos (norm_pos_iff.mpr hy.1.ne_zero)
    rw [Pi.sub_apply, Function.comp_apply, logDet, logDet, hy.2.2, det_congruence,
      Complex.log_ofReal_mul hp hy.2.1, add_sub_cancel_right]
  have hz : gram X Y (logDet h - logDet g ∘ f) z = 0 := by
    rw [← jac_log_norm hf he.self_of_nhds.1]
    exact gram_congr _ _ e
  rw [mul_neg, neg_mul]
  exact congrArg Neg.neg ((hol (hf.of_le (by norm_num))).hessian_of_pluriharmonic hg hh hz)

namespace ComplexCover.Potential
variable {κ M : Type*} [TopologicalSpace M] {a : ComplexCover ι κ M} (b u : a.Potential)

/-- The same change acts on both metrics, with reversed roles. -/
def frameChange (x : M) :
    RealFlux.MetricChange ((u.frame b x).g₀ 0) ((u.frame b x).g 0)
      ((b.frame u x).g 0) ((b.frame u x).g₀ 0) := by
  have h := (b.frame_metric_germ u x).self_of_nhds
  have k := (u.frame_metric_germ b x).self_of_nhds
  simp only [(b.coordinates u x).center, (u.coordinates b x).center] at h k
  exact ⟨jac (b.coordinates u x).map 0 * (jac (u.coordinates b x).map 0)⁻¹,
    by rw [det_mul]; exact h.1.mul (isUnit_nonsing_inv_det _ k.1),
    congruence_via k.1 h.2.1 k.2.2, congruence_via k.1 h.2.2 k.2.1⟩

/-- Ricci form in fixed coordinates, with convention −∂∂̄ log det. -/
def chartRicci (i : κ) (y : ι → ℂ) := -gram X Y (logDet (b.metric i)) y

/-- Compatibility in arbitrary overlapping charts. -/
theorem chartRicci_transition {i j : κ} {y : ι → ℂ}
    (hi : y ∈ (a.e i).source) (hj : a.e i y ∈ (a.e j).target) :
    b.chartRicci i y =
      jac (a.tr i j) y * b.chartRicci j (a.tr i j y) * (jac (a.tr i j) y)ᴴ := by
  apply ricci_pullback ((a.transition i j y hi hj).of_le (by norm_num))
    (b.smooth_logDet (a.tr_mem hj)) (b.smooth_logDet hi)
  filter_upwards [(a.e i).open_source.mem_nhds hi,
    ((a.e i).continuousAt hi).eventually ((a.e j).open_target.mem_nhds hj)] with z hz hw
  exact ⟨a.tr_unit hz hw, (b.metric_det_pos (a.tr_mem hw)).ne', b.congruence hz hw⟩

/-- Both Ricci tensors in the same normal frame at the centre. -/
theorem frame_ricci (x : M) :
    let A := jac (b.coordinates u x).map 0
    let s := b.frame u x
    s.ricci s.g = A * u.chartRicci (a.index x) (a.point x) * Aᴴ ∧
    s.ricci s.g₀ = A * b.chartRicci (a.index x) (a.point x) * Aᴴ := by
  let c := b.coordinates u x
  have d : ContDiffAt ℂ 3 c.map 0 := c.coord.smooth_at.of_le (by norm_num)
  have hm := (b.param_mem u x).self_of_nhds
  rw [← congrArg (u.chartRicci (a.index x)) c.center,
    ← congrArg (b.chartRicci (a.index x)) c.center]
  constructor
  · apply ricci_pullback d (u.smooth_logDet hm) (b.frame u x).smooth_log_g
    filter_upwards [b.frame_metric_germ u x, b.param_mem u x] with y hy h
    exact ⟨hy.1, (u.metric_det_pos h).ne', hy.2.1⟩
  · apply ricci_pullback d (b.smooth_logDet hm) (b.frame u x).smooth_log_g₀
    filter_upwards [b.frame_metric_germ u x, b.param_mem u x] with y hy h
    exact ⟨hy.1, (b.metric_det_pos h).ne', hy.2.2⟩

/-- Ricci of b seen in either normal frame. -/
theorem frame_ricci_swap (x : M) :
    let A := (b.frameChange u x).A
    let s := b.frame u x
    let r := u.frame b x
    s.ricci s.g₀ = A * r.ricci r.g * Aᴴ :=
  congruence_via (u.frame_metric_germ b x).self_of_nhds.1
    (b.frame_ricci u x).2 (u.frame_ricci b x).1

theorem frame_traceRicci_swap (x : M) :
    (b.frame u x).traceRicci = ((u.frame b x).ricci (u.frame b x).g).trace.re := by
  let m := b.frameChange u x
  let r := u.frame b x
  have e := relative_trace_change m.unit m.metric (b.frame_ricci_swap u x)
  have hr : r.g₀ 0 = 1 := r.base
  rw [hr, inv_one, one_mul] at e
  exact congrArg Complex.re e

theorem frame_ricci_bound (x : M) {C : ℝ}
    (hr : let s := u.frame b x
          (s.ricci s.g + (C : ℂ) • s.g 0).PosSemidef ∧
          ((C : ℂ) • s.g 0 - s.ricci s.g).PosSemidef) (i : ι) :
    |((b.frame u x).ricci (b.frame u x).g₀ i i).re| ≤ C := by
  have h₀ : (b.frame u x).g₀ 0 = 1 := (b.frame u x).base
  exact abs_diag_of_form_bounds ((b.frameChange u x).background.symm.trans h₀)
    (b.frame_ricci_swap u x) hr.1 hr.2 i

end ComplexCover.Potential
end Kahler
