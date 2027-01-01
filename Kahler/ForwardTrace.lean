module

public import Kahler.WeightedTrace
public import Kahler.RelativeBochner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Moving Laplacian of the forward trace in a normal chart

Let S = tr₀ g and T = tr_g g₀. At the point of computation the
background is normal and g is diagonal. Differentiation of the trace
uses the original coordinates on a neighborhood. The mixed variation
of the background inverse contributes the bisectional term, and the
background scalar curvature comes from subtracting the log determinants.
-/

@[expose] public section
noncomputable section
namespace Kahler.NormalPair
open ComplexHessian MatrixCalculus Matrix Filter
open scoped Matrix.Norms.Operator ComplexConjugate ComplexOrder Topology RealInnerProductSpace

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (s : NormalPair ι E)

def S := s.traceBase s.g

theorem smooth_S : ContDiffAt ℝ 2 s.S s.x := s.smooth_traceBase s.smooth_g

theorem real_S : ∀ᶠ z in 𝓝 s.x, conj (s.S z) = s.S z := by
  filter_upwards [s.smooth.eventually (by simp), s.baseSmooth.eventually (by simp)] with z hu hb
  have hg : (s.g z)ᴴ = s.g z := by
    ext i j : 1
    exact conj_metric _ _ (hu.of_le (by norm_num)) s.real j i
  have h₀ : (s.g₀ z)ᴴ = s.g₀ z := by
    ext i j : 1
    exact conj_metric _ _ (hb.of_le (by norm_num)) s.baseReal j i
  rw [S, traceBase, inverseBase, ← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul,
    conjTranspose_nonsing_inv, hg, h₀, trace_mul_comm]

theorem S_re : (s.S s.x).re = Wedge.trace s.a := by
  simp [S, traceBase, s.inverseBase_eq, g, s.diag, Wedge.trace, Matrix.trace, weights]

theorem S_re_eq : (s.S s.x).re = Fintype.card ι + s.normalLap s.phi := by
  rw [s.S_re]
  change Wedge.trace s.a = _ + ∑ k, 1 * s.hess s.phi k
  simp [s.hess_phi, Wedge.trace, Finset.sum_sub_distrib]

theorem dz_S (i : ι) : s.component s.S i s.x = ∑ k, s.y i k k :=
  s.dz_traceBase (s.smooth_g.differentiableAt (by norm_num)) i

theorem mixed_inverseBase_diag (k i : ι) :
    (mixedMat s.X s.Y k s.inverseBase s.x i i).re = s.R i k := by
  rw [s.mixed_inverseBase, Matrix.neg_apply, Complex.neg_re, g₀, mixedMat_gram _ _ s.baseSmooth]
  rfl

/-- The diagonal bounds used here follow from the full bisectional
matrix bound used in the background gradient estimate. -/
theorem R_lower {A : ℝ} (h : s.curvatureLower A) (i k : ι) : -A ≤ s.R i k := by
  have ht := (Complex.nonneg_iff.mp ((h k).diag_nonneg (i := i))).1
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Complex.add_re, Complex.ofReal_re, s.mixed_inverseBase_diag] at ht
  linarith only [ht]

theorem hess_S (k : ι) :
    s.hess s.S k =
      ∑ i, (fourth s.X s.Y s.u s.x k i + s.a i * s.R i k) := by
  unfold hess ScalarHessian.diag S traceBase
  rw [metric_trace _ _ (s.smooth_g.mul s.smooth_inverseBase),
    mixedMat_mul_normal _ _ s.smooth_g s.smooth_inverseBase k s.inverseBase_eq
      (s.z_inverseBase k) (s.bar_inverseBase k), Matrix.trace, Complex.re_sum]
  have ha : s.g s.x = weights s.a := s.diag
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.add_apply, Complex.add_re, ha, weights, diagonal_mul,
    Complex.re_ofReal_mul, s.mixed_inverseBase_diag, g, mixedMat_gram _ _ s.smooth]

def scalarBase := (s.ricci s.g₀).trace.re

def traceRicci := ((s.g s.x)⁻¹ * s.ricci s.g₀).trace.re

theorem ricci_base_diag (i : ι) : (s.ricci s.g₀ i i).re = ∑ k, s.R i k := by
  change (-metric s.X s.Y (logDet s.g₀) i i s.x).re = _
  rw [Complex.neg_re]
  change -s.hess (logDet s.g₀) i = _
  rw [s.hess_log_g₀, neg_neg]

theorem scalarBase_eq : s.scalarBase = ∑ i, ∑ k, s.R i k := by
  simp only [scalarBase, Matrix.trace, Matrix.diag_apply, Complex.re_sum, s.ricci_base_diag]

theorem scalarBase_bound {C : ℝ} (hr : ∀ i, |(s.ricci s.g₀ i i).re| ≤ C) :
    |s.scalarBase| ≤ Fintype.card ι * C := by
  simp only [scalarBase, Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => hr i)

theorem traceRicci_eq :
    s.traceRicci = ∑ i, s.w i * (s.ricci s.g₀ i i).re := by
  simp only [traceRicci, s.inv_g, weights, Matrix.trace, Matrix.diag_apply, Complex.re_sum,
    Matrix.diagonal_mul, Complex.re_ofReal_mul]

theorem traceRicci_bound {C : ℝ} (hr : ∀ i, |(s.ricci s.g₀ i i).re| ≤ C) :
    |s.traceRicci| ≤ C * Wedge.trace s.w := by
  rw [s.traceRicci_eq, Wedge.trace, mul_comm C, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (s.w_nonneg i)]
  exact mul_le_mul_of_nonneg_left (hr i) (s.w_nonneg i)

def forwardCurvature := ∑ i, ∑ k, s.w k * (s.a i * s.R i k)

def forwardThird := ∑ i, ∑ k, s.w k * ∑ j, s.w j * ‖s.y i k j‖^2

/-- Exact identity before bounding curvature or discarding any third derivatives. -/
theorem lap_S :
    s.lap s.S = s.forwardCurvature + s.forwardThird + s.normalLap s.F - s.scalarBase := by
  change (∑ k, s.w k * s.hess s.S k) =
    _ + _ + (∑ i, 1 * s.hess s.F i) - s.scalarBase
  rw [s.scalarBase_eq]
  simp only [s.hess_S, s.hess_F, forwardCurvature, forwardThird, one_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mixed _ _ s.smooth k i, ← Finset.mul_sum]
  ring

theorem forwardCurvature_lower {A : ℝ} (hr : ∀ i k, -A ≤ s.R i k) :
    -A * Wedge.trace s.w * Wedge.trace s.a ≤ s.forwardCurvature := by
  unfold forwardCurvature Wedge.trace
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hr i k) (s.pos i).le) (s.w_nonneg k))
  exact le_of_eq (by ring)

variable (H : E → ℂ)

/-- The data for the common weighted-square identity, evaluated
after all spatial derivatives are taken. -/
def forwardFrame : TraceFrame ι ℂ where
  a := s.a
  pos := s.pos
  h := ScalarHessian.grad s.X s.Y H s.x
  y i j := s.y i j j

theorem forwardFrame_third : (s.forwardFrame H).third ≤ s.forwardThird := by
  have h := (s.forwardFrame H).diagonal_le (fun k j i => s.y i k j)
    (fun k j => symm s.X s.Y (s.smooth.of_le (by norm_num)) j k j)
  refine h.trans (le_of_eq ?_)
  simp only [forwardFrame, forwardThird, w, ← div_eq_inv_mul, Finset.sum_div]
  rw [Finset.sum_comm (f := fun i k => ∑ j, ‖s.y i k j‖^2 / s.a j / s.a k)]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_comm

theorem forwardFrame_grad :
    s.movingPairing H H = (s.forwardFrame H).gradSq := by
  simp only [movingPairing, Wedge.metric, real_inner_self_eq_norm_sq, w,
    ← div_eq_inv_mul, TraceFrame.gradSq, forwardFrame]

theorem forwardFrame_cross :
    s.movingPairing H s.S = (s.forwardFrame H).cross := by
  change (∑ i, s.w i * ⟪s.component H i s.x, s.component s.S i s.x⟫) = _
  simp only [s.dz_S, w, ← div_eq_inv_mul, TraceFrame.cross, forwardFrame]
  rfl

theorem lap_S_lower {A : ℝ} (hr : ∀ i k, -A ≤ s.R i k) :
    -A * (s.forwardFrame H).dual * (s.forwardFrame H).trace + (s.forwardFrame H).third +
      s.normalLap s.F - s.scalarBase ≤ s.lap s.S := by
  rw [s.lap_S]
  exact sub_le_sub (add_le_add
    (add_le_add (s.forwardCurvature_lower hr) (s.forwardFrame_third H)) le_rfl) le_rfl

def forwardTest (y : E) := Complex.exp (H y) * s.S y

theorem lap_forwardTest (hh : ContDiffAt ℝ 2 H s.x)
    (rh : ∀ᶠ y in 𝓝 s.x, conj (H y) = H y) :
    s.lap (s.forwardTest H) / Real.exp (H s.x).re =
      (s.lap H + (s.forwardFrame H).gradSq) * (s.forwardFrame H).trace +
        s.lap s.S + 2*(s.forwardFrame H).cross := by
  have h := ScalarHessian.lap_exp_mul s.X s.Y s.w hh s.smooth_S rh s.real_S
  have hg := s.forwardFrame_grad H
  have hc := s.forwardFrame_cross H
  unfold movingPairing at hg hc
  rw [s.S_re, hg, hc] at h
  unfold lap forwardTest
  rw [h, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
  rfl

end Kahler.NormalPair
