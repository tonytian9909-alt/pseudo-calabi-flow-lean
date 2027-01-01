module

public import Kahler.TraceVariation
public import Kahler.InverseComponents
public import Kahler.ScalarHessian
import Mathlib.Tactic.Ring

/-! # The inverse trace of two local Kähler metrics

The analytic data are two real C⁴ potentials at a point in a common
coordinate domain. We assume normal coordinates for the background
metric and a diagonal moving metric there. The log density, derivatives
of the inverse and curvature contractions are computed from these data.
-/
@[expose] public section
noncomputable section
namespace Kahler
open ComplexHessian MatrixCalculus Matrix
open scoped Matrix.Norms.Operator ComplexConjugate Topology

/-- Two local potentials in fixed coordinates. X and Y represent the
real and imaginary coordinate axes. Only their values as directions
are used for these local identities. -/
structure NormalPair (ι E : Type*) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] where
  X : ι → E
  Y : ι → E
  x : E
  b : E → ℂ
  u : E → ℂ
  baseReal : ∀ y, conj (b y) = b y
  real : ∀ y, conj (u y) = u y
  baseSmooth : ContDiffAt ℝ 4 b x
  smooth : ContDiffAt ℝ 4 u x
  a : ι → ℝ
  pos : ∀ i, 0 < a i
  base : gram X Y b x = 1
  normal : ∀ k i j, third X Y b x k i j = 0
  diag : gram X Y u x = weights a

namespace NormalPair
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (s : NormalPair ι E)

def g₀ := gram s.X s.Y s.b
def g := gram s.X s.Y s.u
def w (i : ι) := (s.a i)⁻¹
def R (i j : ι) := -fourth s.X s.Y s.b s.x j i
def y := third s.X s.Y s.u s.x
def T (z : E) := ((s.g z)⁻¹ * s.g₀ z).trace
def F := fun z => logDet s.g z - logDet s.g₀ z
def hess (f : E → ℂ) := ScalarHessian.diag s.X s.Y f s.x
def lap (f : E → ℂ) := ScalarHessian.lap s.X s.Y s.w f s.x

theorem smooth_g₀ : ContDiffAt ℝ 2 s.g₀ s.x :=
  contDiff_gram _ _ s.baseSmooth (by norm_num)
theorem smooth_g : ContDiffAt ℝ 2 s.g s.x :=
  contDiff_gram _ _ s.smooth (by norm_num)
theorem inv_g : (s.g s.x)⁻¹ = weights s.w := by
  rw [g, s.diag, weights_inv s.pos]
  rfl
theorem unit_g : IsUnit (s.g s.x).det :=
  isUnit_iff_ne_zero.mpr (Complex.slitPlane_ne_zero (gram_slit s.X s.Y s.pos s.diag))

theorem symmetry (i j : ι) : s.R i j = s.R j i :=
  congrArg Neg.neg (mixed _ _ s.baseSmooth _ _)

theorem z_base (k : ι) : zMat s.X s.Y k s.g₀ s.x = 0 := by
  ext i j : 1
  exact (zMat_gram s.X s.Y (s.baseSmooth.of_le (by norm_num)) k i j).trans (s.normal k i j)

theorem bar_base (k : ι) : barMat s.X s.Y k s.g₀ s.x = 0 := by
  have h : barMat s.X s.Y k s.g₀ s.x = (zMat s.X s.Y k s.g₀ s.x)ᴴ :=
    barMat_gram s.X s.Y (s.baseSmooth.of_le (by norm_num)) s.baseReal k
  rw [h, s.z_base, conjTranspose_zero]

theorem value : s.T s.x = (Wedge.trace s.w : ℂ) := by
  have h : s.g₀ s.x = 1 := s.base
  rw [T, h, mul_one, s.inv_g]
  simp [Matrix.trace, weights, Wedge.trace]

/-- In the background normal frame the mixed differential of the
background factor is the negative of the curvature contraction. -/
theorem hess_T (k : ι) :
    s.hess s.T k = ∑ i, ((mixedMat s.X s.Y k (fun z => (s.g z)⁻¹) s.x i i).re -
      s.w i * s.R i k) := by
  have hi := contDiff_inv s.smooth_g s.unit_g
  unfold hess ScalarHessian.diag T
  rw [metric_trace s.X s.Y (hi.mul s.smooth_g₀)]
  rw [mixedMat_mul_normal s.X s.Y hi s.smooth_g₀ k s.base (s.z_base k) (s.bar_base k),
    s.inv_g, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, Matrix.add_apply, Complex.add_re, weights, diagonal_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, g₀, mixedMat_gram _ _ s.baseSmooth, R, mul_neg, sub_neg_eq_add]


theorem smooth_T : ContDiffAt ℝ 2 s.T s.x :=
  (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap.contDiff.contDiffAt.comp s.x
    ((contDiff_inv s.smooth_g s.unit_g).mul s.smooth_g₀)

theorem base_weights : s.g₀ s.x = weights (fun _ => 1) := by
  rw [g₀, s.base, weights]
  simp

theorem smooth_log_g : ContDiffAt ℝ 2 (logDet s.g) s.x :=
  contDiff_logDet s.smooth_g (gram_slit _ _ s.pos s.diag)

theorem smooth_log_g₀ : ContDiffAt ℝ 2 (logDet s.g₀) s.x :=
  contDiff_logDet s.smooth_g₀ (gram_slit _ _ (fun _ => zero_lt_one) s.base_weights)

theorem smooth_F : ContDiffAt ℝ 2 s.F s.x := s.smooth_log_g.sub s.smooth_log_g₀

theorem hess_log_g₀ (k : ι) :
    s.hess (logDet s.g₀) k = -∑ i, s.R k i := by
  have h := logDet_gram s.X s.Y s.baseSmooth s.baseReal
    (fun _ => zero_lt_one) s.base_weights k
  simpa [hess, ScalarHessian.diag, R, g₀, s.normal, mixed _ _ s.baseSmooth k] using h

/-- First derivative of the inverse trace. No eigenvectors are
differentiated. -/
theorem dz_T (k : ι) :
    dz (s.X k) (s.Y k) s.T s.x = InverseTrace.gradient s.w s.y k := by
  have h₀ : s.g₀ s.x = 1 := s.base
  have dg := s.smooth_g.differentiableAt (by norm_num)
  have db := s.smooth_g₀.differentiableAt (by norm_num)
  have hi := inverse_differentiableAt dg s.unit_g
  have hz := s.z_base k
  unfold zMat at hz
  unfold T
  rw [dz_eq, trace_dir _ _ _ (hi.fun_mul db),
    direction_mul _ _ _ hi db, h₀, mul_one, hz, mul_zero, add_zero,
    direction_inv _ _ _ dg s.unit_g, s.inv_g, Matrix.trace_neg, Matrix.trace,
    InverseTrace.gradient]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : direction (s.X k) (s.Y k) (-Complex.I) s.g s.x i i = s.y k i i :=
    zMat_gram _ _ (s.smooth.of_le (by norm_num)) k i i
  rw [diag_apply, weights, mul_diagonal, diagonal_mul, h, Complex.real_smul,
    Complex.ofReal_pow]
  ring


theorem hess_F (k : ι) :
    s.hess s.F k = ∑ i, (s.R k i + s.w i * (fourth s.X s.Y s.u s.x k i -
      ∑ j, s.w j * ‖s.y k i j‖^2)) := by
  have h := ScalarHessian.diag_linear s.X s.Y 1 (-1)
    s.smooth_log_g s.smooth_log_g₀ k
  simp only [Complex.ofReal_one, Complex.ofReal_neg, neg_one_mul, one_mul,
    ← sub_eq_add_neg] at h
  change s.hess s.F k = s.hess (logDet s.g) k - s.hess (logDet s.g₀) k at h
  have a := logDet_gram s.X s.Y s.smooth s.real s.pos s.diag k
  rw [h, s.hess_log_g₀, sub_neg_eq_add, add_comm, Finset.sum_add_distrib]
  exact congrArg (_ + ·) a

/-- The inverse trace formula follows directly from the two local
potentials, without component identities as additional hypotheses. -/
theorem lap_T :
    s.lap s.T = InverseTrace.curvature s.w s.R + InverseTrace.third s.w s.y -
      ∑ i, s.w i ^ 2 * s.hess s.F i := by
  change (∑ k, s.w k * s.hess s.T k) = _
  simp_rw [s.hess_T]
  exact InverseTrace.of_components (symm s.X s.Y (s.smooth.of_le (by norm_num)))
    (mixed _ _ s.smooth) (inverse_gram _ _ s.smooth s.real s.pos s.diag) s.hess_F

/-- The local potential difference needs no global additive normalization. -/
def phi (z : E) := s.u z - s.b z

theorem smooth_phi : ContDiffAt ℝ 4 s.phi s.x := s.smooth.sub s.baseSmooth

theorem hess_phi (i : ι) : s.hess s.phi i = s.a i - 1 := by
  have h := ScalarHessian.diag_linear s.X s.Y 1 (-1)
    (s.smooth.of_le (by norm_num)) (s.baseSmooth.of_le (by norm_num)) i
  simp only [Complex.ofReal_one, Complex.ofReal_neg, neg_one_mul, one_mul,
    ← sub_eq_add_neg] at h
  change s.hess s.phi i = (gram s.X s.Y s.u s.x i i).re -
    (gram s.X s.Y s.b s.x i i).re at h
  simpa [s.diag, s.base, weights] using h

theorem lap_phi : s.lap s.phi = Fintype.card ι - Wedge.trace s.w :=
  ScalarHessian.lap_potential s.X s.Y s.pos s.hess_phi

private theorem real_gram {v : E → ℂ} (hv : ContDiffAt ℝ 4 v s.x)
    (hr : ∀ z, conj (v z) = v z) :
    ∀ᶠ z in 𝓝 s.x, (gram s.X s.Y v z)ᴴ = gram s.X s.Y v z := by
  filter_upwards [hv.eventually (by simp)] with z hz
  ext i j : 1
  exact conj_metric s.X s.Y (hz.of_le (by norm_num)) hr j i

theorem real_T : ∀ᶠ z in 𝓝 s.x, conj (s.T z) = s.T z := by
  filter_upwards [s.real_gram s.smooth s.real, s.real_gram s.baseSmooth s.baseReal]
    with z hg hb
  change (s.g z)ᴴ = s.g z at hg
  change (s.g₀ z)ᴴ = s.g₀ z at hb
  rw [T, ← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul,
    conjTranspose_nonsing_inv, hb, hg, trace_mul_comm]

private theorem real_log {v : E → ℂ} (hv : ContDiffAt ℝ 4 v s.x)
    (hr : ∀ z, conj (v z) = v z) (hd : (gram s.X s.Y v s.x).det ∈ Complex.slitPlane) :
    ∀ᶠ z in 𝓝 s.x, conj (logDet (gram s.X s.Y v) z) = logDet (gram s.X s.Y v) z := by
  have h := contDiffAt_det (contDiff_gram s.X s.Y hv (m := 2) (by norm_num))
  filter_upwards [s.real_gram hv hr,
    h.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hd)] with z hz ha
  rw [logDet, ← Complex.log_conj _ (Complex.slitPlane_arg_ne_pi ha),
    ← Complex.star_def, ← det_conjTranspose, hz]

theorem real_F : ∀ᶠ z in 𝓝 s.x, conj (s.F z) = s.F z := by
  filter_upwards [s.real_log s.smooth s.real (gram_slit _ _ s.pos s.diag),
    s.real_log s.baseSmooth s.baseReal (gram_slit _ _ (fun _ => zero_lt_one) s.base_weights)]
    with z hg hb
  exact (map_sub _ _ _).trans (congrArg₂ (· - ·) hg hb)

end NormalPair
end Kahler
