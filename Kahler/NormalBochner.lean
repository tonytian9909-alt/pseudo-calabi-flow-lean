module

public import Kahler.NormalPair
public import Kahler.MetricComparison
public import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bochner's identity in fixed complex coordinates

Here the normal member `s.g₀` of a `NormalPair` is the metric of the
Laplacian. For the pressure test this is the **moving** metric. The
other member `s.g` plays the role of reference metric. The log volume
ratio therefore has the opposite sign from `s.F`.

The columns of ∂P are kept in the coordinate basis. Curvature appears
by taking two derivatives of the inverse metric, without a parallel
frame or an assumed commutation formula for the covector Laplacian.
-/

@[expose] public section
noncomputable section
namespace Kahler
open ComplexHessian MatrixCalculus Matrix Filter
open scoped Matrix.Norms.Operator ComplexConjugate Topology RealInnerProductSpace

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Derivatives
variable (X Y : ι → E) {x : E} {u : E → ℂ}

/-- Mixed derivative of the i-th component of ∂u. -/
theorem ComplexHessian.metric_dz (hu : ContDiffAt ℝ 3 u x) (k i : ι) :
    metric X Y (dz (X i) (Y i) u) k k x = third X Y u x i k k := by
  rw [← symm X Y hu k i k]
  apply dz_congr
  filter_upwards [hu.eventually (by simp)] with y hy
  exact (dz_dbar _ _ _ _ (hy.of_le (by norm_num))).symm

/-- Fourth derivatives with free indices i, j. This also applies
off the diagonal, where both sides can be non-real. -/
theorem ComplexHessian.mixed_entry (hu : ContDiffAt ℝ 4 u x) (k i j : ι) :
    metric X Y (metric X Y u i j) k k x = metric X Y (metric X Y u k k) i j x := by
  have he : dbar (X k) (Y k) (metric X Y u i j) =ᶠ[𝓝 x]
      dbar (X j) (Y j) (metric X Y u i k) := by
    filter_upwards [hu.eventually (by simp)] with y hy
    exact symm_bar X Y (hy.of_le (by norm_num)) k i j
  rw [metric, dz_congr _ _ he, dz_dbar _ _ _ _ (contDiff_metric X Y hu (by norm_num) i k)]
  change _ = dz (X i) (Y i) (dbar (X j) (Y j) (metric X Y u k k)) x
  rw [dz_dbar _ _ _ _ (contDiff_metric X Y hu (by norm_num) k k)]
  apply dbar_congr
  filter_upwards [hu.eventually (by simp)] with y hy
  exact symm X Y (hy.of_le (by norm_num)) k i k

private theorem smooth_conj {n : WithTop ℕ∞} (hu : ContDiffAt ℝ n u x) :
    ContDiffAt ℝ n (fun y => conj (u y)) x :=
  Complex.conjCLE.contDiff.contDiffAt.comp x hu

/-- Both Hessian squares occur when differentiating the norm square
of a complex component. There is no reality assumption on u. -/
theorem ScalarHessian.diag_norm (hu : ContDiffAt ℝ 2 u x) (k : ι) :
    ScalarHessian.diag X Y (fun y => u y * conj (u y)) x k =
      2 * ⟪u x, metric X Y u k k x⟫ + ‖dz (X k) (Y k) u x‖^2 +
        ‖dbar (X k) (Y k) u x‖^2 := by
  have hc := smooth_conj hu
  have du := hu.differentiableAt (by norm_num)
  have he : conj (metric X Y u k k x) = metric X Y (fun y => conj (u y)) k k x :=
    conj_dz_dbar _ _ _ _ hu hc EventuallyEq.rfl
  rw [ScalarHessian.diag, ScalarHessian.metric_mul X Y hu hc, ← he,
    ← conj_dz _ _ du, ← conj_dbar _ _ du, Complex.mul_conj', Complex.conj_mul',
    ← Complex.ofReal_pow, ← Complex.ofReal_pow]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.inner, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

end Derivatives

namespace NormalPair
variable [Fintype ι] [DecidableEq ι] (s : NormalPair ι E)

def inverseBase (z : E) := (s.g₀ z)⁻¹
def normalLap (f : E → ℂ) := ScalarHessian.lap s.X s.Y (fun _ => 1) f s.x
def ricci (g : E → Matrix ι ι ℂ) := -gram s.X s.Y (logDet g) s.x
def reverseLogDensity (z : E) := logDet s.g₀ z - logDet s.g z

theorem reverseLogDensity_eq (z : E) : s.reverseLogDensity z = -s.F z := by
  rw [reverseLogDensity, F, neg_sub]

theorem smooth_reverseLogDensity : ContDiffAt ℝ 2 s.reverseLogDensity s.x :=
  s.smooth_log_g₀.sub s.smooth_log_g

theorem real_reverseLogDensity :
    ∀ᶠ y in 𝓝 s.x, conj (s.reverseLogDensity y) = s.reverseLogDensity y := by
  filter_upwards [s.real_F] with y hy
  rw [s.reverseLogDensity_eq, map_neg, hy]

/-- The Ricci identity for all entries, prior to contraction. -/
theorem ricci_change :
    s.ricci s.g₀ = s.ricci s.g - gram s.X s.Y s.reverseLogDensity s.x := by
  ext i j : 1
  have h := ScalarHessian.metric_linear s.X s.Y 1 (-1) s.smooth_log_g₀ s.smooth_log_g i j
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at h
  change -metric s.X s.Y (logDet s.g₀) i j s.x =
    -metric s.X s.Y (logDet s.g) i j s.x - metric s.X s.Y s.reverseLogDensity i j s.x
  unfold reverseLogDensity
  rw [h]
  ring

theorem unit_base : IsUnit (s.g₀ s.x).det := by
  rw [g₀, s.base, det_one]
  exact isUnit_one

theorem smooth_inverseBase : ContDiffAt ℝ 2 s.inverseBase s.x :=
  contDiff_inv s.smooth_g₀ s.unit_base

theorem inverseBase_eq : s.inverseBase s.x = 1 := by
  simp [inverseBase, g₀, s.base]

theorem z_inverseBase (k : ι) : zMat s.X s.Y k s.inverseBase s.x = 0 := by
  have hz := s.z_base k
  unfold zMat at hz ⊢
  unfold inverseBase
  rw [direction_inv _ _ _ (s.smooth_g₀.differentiableAt (by norm_num))
    s.unit_base, hz, mul_zero, zero_mul, neg_zero]

theorem bar_inverseBase (k : ι) : barMat s.X s.Y k s.inverseBase s.x = 0 := by
  have hb := s.bar_base k
  unfold barMat at hb ⊢
  unfold inverseBase
  rw [direction_inv _ _ _ (s.smooth_g₀.differentiableAt (by norm_num))
    s.unit_base, hb, mul_zero, zero_mul, neg_zero]

theorem mixed_inverseBase (k : ι) :
    mixedMat s.X s.Y k s.inverseBase s.x = -mixedMat s.X s.Y k s.g₀ s.x := by
  have h : (s.g₀ s.x)⁻¹ = 1 := s.inverseBase_eq
  have hz := s.z_base k
  have hb := s.bar_base k
  unfold zMat at hz
  unfold barMat at hb
  unfold mixedMat zMat barMat inverseBase
  rw [mixed_inverse _ _ _ _ _ _ s.smooth_g₀ s.unit_base, hz, hb, h]
  simp

theorem logDet_entry (i j : ι) :
    metric s.X s.Y (logDet s.g₀) i j s.x =
      ∑ k, metric s.X s.Y (metric s.X s.Y s.b k k) i j s.x := by
  have h : (s.g₀ s.x)⁻¹ = 1 := s.inverseBase_eq
  have hz := s.z_base i
  unfold zMat at hz
  have hb : ContDiffAt ℝ 1 (barMat s.X s.Y j s.g₀) s.x :=
    contDiff_direction _ _ _ s.smooth_g₀ (by norm_num)
  rw [metric, dz_eq, dbar_eq,
    mixed_logDet _ _ _ _ _ _ s.smooth_g₀
      (gram_slit s.X s.Y (fun _ => zero_lt_one) s.base_weights),
    h, hz, mul_zero, zero_mul, zero_mul, sub_zero, one_mul, Matrix.trace]
  refine Finset.sum_congr rfl fun k _ => ?_
  change zMat s.X s.Y i (barMat s.X s.Y j s.g₀) s.x k k = _
  rw [zMat_entry s.X s.Y (hb.differentiableAt one_ne_zero)]
  apply dz_congr
  filter_upwards [s.smooth_g₀.eventually (by simp)] with y hy
  exact barMat_entry _ _ (hy.differentiableAt (by norm_num)) j k k

/-- The full coordinate matrix of Ricci is the traced second
derivative of the inverse at the normal origin. -/
theorem lap_inverseBase :
    (∑ k, mixedMat s.X s.Y k s.inverseBase s.x) = s.ricci s.g₀ := by
  ext i j : 1
  change _ = -metric s.X s.Y (logDet s.g₀) i j s.x
  rw [Matrix.sum_apply, s.logDet_entry, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [s.mixed_inverseBase, Matrix.neg_apply, mixedMat_entry _ _ s.smooth_g₀]
  exact congrArg Neg.neg (mixed_entry _ _ s.baseSmooth k i j)

variable {A : E → Matrix ι ι ℂ} {P : E → ℂ}

/-- Contraction with the inverse metric as a function on the chart. -/
def traceBase (A : E → Matrix ι ι ℂ) (z : E) := (A z * s.inverseBase z).trace

theorem smooth_traceBase (ha : ContDiffAt ℝ 2 A s.x) :
    ContDiffAt ℝ 2 (s.traceBase A) s.x :=
  (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap.contDiff.contDiffAt.comp s.x
    (ha.mul s.smooth_inverseBase)

theorem dz_traceBase (ha : DifferentiableAt ℝ A s.x) (k : ι) :
    dz (s.X k) (s.Y k) (s.traceBase A) s.x =
      ∑ i, dz (s.X k) (s.Y k) (fun z => A z i i) s.x := by
  have hi := s.smooth_inverseBase.differentiableAt (by norm_num)
  have hz := s.z_inverseBase k
  unfold zMat at hz
  unfold traceBase
  rw [dz_eq, trace_dir _ _ _ (ha.fun_mul hi), direction_mul _ _ _ ha hi,
    s.inverseBase_eq, hz, mul_one, mul_zero, add_zero, Matrix.trace]
  exact Finset.sum_congr rfl fun i _ => direction_entry _ _ _ ha i i

/-- The inverse-metric contribution to the Laplacian of a contraction
is the trace against Ricci. This formula is independent of P. -/
theorem lap_traceBase (ha : ContDiffAt ℝ 2 A s.x) :
    s.normalLap (s.traceBase A) =
      (∑ i, s.normalLap (fun z => A z i i)) + (A s.x * s.ricci s.g₀).trace.re := by
  unfold normalLap ScalarHessian.lap ScalarHessian.diag traceBase
  simp only [one_mul, metric_trace _ _ (ha.mul s.smooth_inverseBase),
    mixedMat_mul_normal _ _ ha s.smooth_inverseBase _ s.inverseBase_eq
      (s.z_inverseBase _) (s.bar_inverseBase _), Matrix.trace_add, Complex.add_re,
      Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => by
      simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, mixedMat_entry _ _ ha]
  · rw [← s.lap_inverseBase, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]

/-- Use the variable-coefficient Laplacian before differentiating. -/
def complexLap (P : E → ℂ) := s.traceBase (gram s.X s.Y P)

theorem complexLap_re (P : E → ℂ) :
    (s.complexLap P s.x).re = s.normalLap P := by
  simp only [complexLap, traceBase, s.inverseBase_eq, mul_one, Matrix.trace,
    Matrix.diag_apply, Complex.re_sum, normalLap, ScalarHessian.lap, one_mul]
  rfl

def component (P : E → ℂ) (i : ι) := dz (s.X i) (s.Y i) P

theorem smooth_component (hp : ContDiffAt ℝ 3 P s.x) (i : ι) :
    ContDiffAt ℝ 2 (s.component P i) s.x :=
  contDiff_dz _ _ hp (by norm_num)

theorem dz_complexLap (hp : ContDiffAt ℝ 3 P s.x) (i : ι) :
    s.component (s.complexLap P) i s.x =
      ∑ k, metric s.X s.Y (s.component P i) k k s.x := by
  have hg : ContDiffAt ℝ 1 (gram s.X s.Y P) s.x := contDiff_gram _ _ hp (by norm_num)
  unfold component complexLap
  rw [s.dz_traceBase (hg.differentiableAt one_ne_zero)]
  exact Finset.sum_congr rfl fun k _ => (metric_dz _ _ hp k i).symm

def gradientTensor (P : E → ℂ) (z : E) : Matrix ι ι ℂ :=
  Matrix.of fun i j => s.component P i z * conj (s.component P j z)

theorem smooth_gradientTensor (hp : ContDiffAt ℝ 3 P s.x) :
    ContDiffAt ℝ 2 (s.gradientTensor P) s.x :=
  contDiffAt_entries.mpr fun i j =>
    (s.smooth_component hp i).mul (smooth_conj (s.smooth_component hp j))

/-- Squared norm of ∂P for the varying metric. -/
def normSq (P : E → ℂ) := s.traceBase (s.gradientTensor P)

theorem smooth_normSq (hp : ContDiffAt ℝ 3 P s.x) :
    ContDiffAt ℝ 2 (s.normSq P) s.x :=
  s.smooth_traceBase (s.smooth_gradientTensor hp)

theorem real_normSq (P : E → ℂ) :
    ∀ᶠ z in 𝓝 s.x, conj (s.normSq P z) = s.normSq P z := by
  filter_upwards [s.baseSmooth.eventually (by simp)] with z hz
  have he : (s.g₀ z)ᴴ = s.g₀ z := by
    ext i j : 1
    exact conj_metric _ _ (hz.of_le (by norm_num)) s.baseReal j i
  have ht : (s.gradientTensor P z)ᴴ = s.gradientTensor P z := by
    ext i j : 1
    simp [gradientTensor, mul_comm]
  rw [normSq, traceBase, ← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul,
    inverseBase, conjTranspose_nonsing_inv, he, ht, trace_mul_comm]

theorem normSq_re (P : E → ℂ) :
    (s.normSq P s.x).re = ∑ i, ‖s.component P i s.x‖^2 := by
  simp only [normSq, traceBase, s.inverseBase_eq, mul_one, Matrix.trace, diag_apply,
    gradientTensor, Matrix.of_apply, Complex.re_sum, Complex.mul_conj',
    ← Complex.ofReal_pow, Complex.ofReal_re]

def normalPairing (P V : E → ℂ) := ∑ i, ⟪s.component P i s.x, s.component V i s.x⟫

theorem normalPairing_self (P : E → ℂ) :
    s.normalPairing P P = (s.normSq P s.x).re := by
  simp only [normalPairing, real_inner_self_eq_norm_sq, s.normSq_re]

theorem normSq_nonneg (P : E → ℂ) : 0 ≤ (s.normSq P s.x).re := by
  rw [s.normSq_re]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem normalPairing_gram (P V : E → ℂ) :
    s.normalPairing P V ^ 2 ≤ (s.normSq P s.x).re * (s.normSq V s.x).re := by
  have h := Wedge.metric_gram (ι := ι) (w := fun _ => 1) (fun _ => zero_le_one)
    (fun i => s.component P i s.x) (fun i => s.component V i s.x)
  simpa only [normalPairing, Wedge.metric, one_mul, real_inner_self_eq_norm_sq, s.normSq_re]
    using h

theorem component_sub {a : E → ℂ} (hp : DifferentiableAt ℝ P s.x)
    (ha : DifferentiableAt ℝ a s.x) (i : ι) :
    s.component (P-a) i s.x = s.component P i s.x - s.component a i s.x := by
  have h := ScalarHessian.grad_linear s.X s.Y 1 (-1) hp ha i
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at h
  exact h

/-- The two sums use ∂ and ∂̄ on the components of ∂P. -/
def pureEnergy (P : E → ℂ) :=
  ∑ i, ∑ k, ‖dz (s.X k) (s.Y k) (s.component P i) s.x‖^2

def mixedEnergy (P : E → ℂ) :=
  ∑ i, ∑ k, ‖dbar (s.X k) (s.Y k) (s.component P i) s.x‖^2

theorem mixedEnergy_eq (hp : ContDiffAt ℝ 2 P s.x) :
    s.mixedEnergy P = ∑ i, ∑ k, ‖metric s.X s.Y P i k s.x‖^2 := by
  simp only [mixedEnergy, component, metric, dz_dbar _ _ _ _ hp]

theorem pureEnergy_nonneg (P : E → ℂ) : 0 ≤ s.pureEnergy P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem mixedEnergy_nonneg (P : E → ℂ) : 0 ≤ s.mixedEnergy P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

def contract (P : E → ℂ) (A : Matrix ι ι ℂ) := (s.gradientTensor P s.x * A).trace.re

theorem contract_change (P : E → ℂ) :
    s.contract P (s.ricci s.g₀) =
      s.contract P (s.ricci s.g) - s.contract P (gram s.X s.Y s.reverseLogDensity s.x) := by
  rw [s.ricci_change, contract, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  rfl

private theorem lap_component (hp : ContDiffAt ℝ 3 P s.x) (i : ι) :
    s.normalLap (fun z => s.gradientTensor P z i i) =
      2 * ⟪s.component P i s.x, s.component (s.complexLap P) i s.x⟫ +
      (∑ k, ‖dz (s.X k) (s.Y k) (s.component P i) s.x‖^2) +
      (∑ k, ‖dbar (s.X k) (s.Y k) (s.component P i) s.x‖^2) := by
  simp only [normalLap, ScalarHessian.lap, one_mul, gradientTensor, Matrix.of_apply,
    ScalarHessian.diag_norm _ _ (s.smooth_component hp i), Finset.sum_add_distrib,
    s.dz_complexLap hp, inner_sum, Finset.mul_sum]

/-- Bochner identity with the gradient of the actual Laplacian. -/
theorem bochner (hp : ContDiffAt ℝ 3 P s.x) :
    s.normalLap (s.normSq P) =
      2 * s.normalPairing P (s.complexLap P) + s.pureEnergy P + s.mixedEnergy P +
        s.contract P (s.ricci s.g₀) := by
  unfold normSq
  rw [s.lap_traceBase (s.smooth_gradientTensor hp)]
  simp only [s.lap_component hp, Finset.sum_add_distrib, ← Finset.mul_sum]
  rfl

open scoped ComplexOrder

/-- Evaluation on the dual of ∂P at the normal point. -/
theorem contract_nonneg (P : E → ℂ) {B : Matrix ι ι ℂ} (hb : B.PosSemidef) :
    0 ≤ s.contract P B := by
  let v : ι → ℂ := fun i => s.component P i s.x
  have he : s.gradientTensor P s.x = Matrix.vecMulVec v (star v) := rfl
  rw [contract, he, trace_mul_comm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  exact (Complex.nonneg_iff.mp (hb.dotProduct_mulVec_nonneg v)).1

theorem contract_reference (P : E → ℂ) :
    s.contract P (s.g s.x) = ∑ i, s.a i * ‖s.component P i s.x‖^2 := by
  have he : s.g s.x = weights s.a := s.diag
  simp only [contract, he, Matrix.trace, Matrix.diag_apply, weights, Matrix.mul_diagonal,
    gradientTensor, Matrix.of_apply, Complex.re_sum, Complex.re_mul_ofReal, Complex.mul_conj',
    ← Complex.ofReal_pow, Complex.ofReal_re]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- A reference Ricci lower bound as a Hermitian form. The diagonal
entries a are now those of the reference metric in the normal frame. -/
theorem contract_ricci_lower (P : E → ℂ) {C : ℝ} (hc : 0 ≤ C)
    (hr : (s.ricci s.g + (C:ℂ) • s.g s.x).PosSemidef) :
    -(C * Wedge.trace s.a * (s.normSq P s.x).re) ≤ s.contract P (s.ricci s.g) := by
  have h := s.contract_nonneg P hr
  have he : s.contract P (s.ricci s.g + (C:ℂ) • s.g s.x) =
      s.contract P (s.ricci s.g) + C * s.contract P (s.g s.x) := by
    simp only [contract, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
  rw [he] at h
  have ht : s.contract P (s.g s.x) ≤ Wedge.trace s.a * (s.normSq P s.x).re := by
    rw [s.contract_reference, s.normSq_re, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact Finset.single_le_sum (f := s.a) (fun j _ => (s.pos j).le) (Finset.mem_univ i)
  linarith only [h, mul_le_mul_of_nonneg_left ht hc]

theorem referenceTrace_nonneg : 0 ≤ Wedge.trace s.a :=
  Finset.sum_nonneg fun i _ => (s.pos i).le

/-- Comparing the full normal norm against the diagonal reference norm
uses one trace, not a bound on any derivative of either metric. -/
theorem normSq_compare (P : E → ℂ) :
    (s.normSq P s.x).re ≤ Wedge.trace s.a *
      Wedge.metric s.w (fun i => s.component P i s.x) (fun i => s.component P i s.x) := by
  have h := Wedge.metric_compare (a := fun _ => 1) (b := s.w)
    (fun _ => zero_le_one) (fun i => inv_pos.mpr (s.pos i)) (fun i => s.component P i s.x)
  simpa only [normSq_re, Wedge.metric, Wedge.trace, w, real_inner_self_eq_norm_sq, one_mul,
    one_div, inv_inv] using h

/-- Trace a two-sided bound by the reference form at the normal point. -/
theorem trace_abs_le {B : Matrix ι ι ℂ} {C : ℝ}
    (hl : (B + (C:ℂ) • s.g s.x).PosSemidef)
    (hu : ((C:ℂ) • s.g s.x - B).PosSemidef) :
    |B.trace.re| ≤ C * Wedge.trace s.a := by
  have hz : (s.g s.x).trace.re = Wedge.trace s.a := by
    simp [g, s.diag, Matrix.trace, MatrixCalculus.weights, Wedge.trace]
  have l := (Complex.nonneg_iff.mp hl.trace_nonneg).1
  have u := (Complex.nonneg_iff.mp hu.trace_nonneg).1
  rw [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul,
    hz] at l
  rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul,
    hz] at u
  exact abs_le.mpr ⟨by linarith only [l], by linarith only [u]⟩

theorem normalLap_eq (P : E → ℂ) :
    s.normalLap P = (gram s.X s.Y P s.x).trace.re := by
  simpa only [complexLap, traceBase, s.inverseBase_eq, mul_one] using (s.complexLap_re P).symm

end NormalPair
end Kahler
