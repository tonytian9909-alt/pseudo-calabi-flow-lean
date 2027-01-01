module

public import Kahler.WeightedBochner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Moving Laplacian of the background gradient of the potential

Here `g₀` is the fixed background, normal at the chosen point, and `g`
is the moving metric, diagonal there. The mixed derivatives of the
background inverse are bisectional curvature matrices. The gradient
of the log volume ratio enters through the third derivatives of φ.
-/

@[expose] public section
noncomputable section
namespace Kahler.NormalPair
open ComplexHessian MatrixCalculus Matrix Filter
open scoped Matrix.Norms.Operator ComplexConjugate ComplexOrder Topology RealInnerProductSpace

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (s : NormalPair ι E)

theorem third_phi (i k j : ι) :
    third s.X s.Y s.phi s.x i k j = s.y i k j := by
  have he : metric s.X s.Y s.phi k j =ᶠ[𝓝 s.x]
      (fun z => metric s.X s.Y s.u k j z - metric s.X s.Y s.b k j z) := by
    filter_upwards [s.smooth.eventually (by simp), s.baseSmooth.eventually (by simp)] with z hu hb
    have h := ScalarHessian.metric_linear s.X s.Y 1 (-1)
      (hu.of_le (by norm_num)) (hb.of_le (by norm_num)) k j
    simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at h
    exact h
  have h := ScalarHessian.grad_linear s.X s.Y 1 (-1)
    ((contDiff_metric s.X s.Y s.smooth (m := 1) (by norm_num) k j).differentiableAt one_ne_zero)
    ((contDiff_metric s.X s.Y s.baseSmooth (m := 1) (by norm_num) k j).differentiableAt one_ne_zero) i
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg, ScalarHessian.grad] at h
  rw [third, dz_congr _ _ he, h]
  change s.y i k j - third s.X s.Y s.b s.x i k j = _
  rw [s.normal, sub_zero]

/-- Differentiate the two log determinants in the original coordinates. -/
theorem dz_F (i : ι) :
    s.component s.F i s.x =
      ∑ k, (s.w k : ℂ) * metric s.X s.Y (s.component s.phi i) k k s.x := by
  have h := ScalarHessian.grad_linear s.X s.Y 1 (-1)
    (s.smooth_log_g.differentiableAt (by norm_num))
    (s.smooth_log_g₀.differentiableAt (by norm_num)) i
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg, ScalarHessian.grad, dz_eq] at h
  have hb := s.z_base i
  unfold zMat at hb
  unfold component F
  rw [dz_eq, h, dir_logDet _ _ _ (s.smooth_g.of_le (by norm_num))
      (gram_slit _ _ s.pos s.diag),
    dir_logDet _ _ _ (s.smooth_g₀.of_le (by norm_num))
      (gram_slit _ _ (fun _ => zero_lt_one) s.base_weights),
    hb, mul_zero, trace_zero, sub_zero, s.inv_g, Matrix.trace]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [diag_apply, weights, diagonal_mul, ← dz_eq, metric_dz _ _
    (s.smooth_phi.of_le (by norm_num)), s.third_phi]
  exact congrArg ((s.w k : ℂ) * ·) (zMat_gram _ _ (s.smooth.of_le (by norm_num)) i k k)

/-- Full mixed Hessian of φ, without first taking real parts. -/
theorem dbar_component_phi (k i : ι) :
    dbar (s.X k) (s.Y k) (s.component s.phi i) s.x =
      if i = k then ((s.a k - 1 : ℝ) : ℂ) else 0 := by
  have h := ScalarHessian.metric_linear s.X s.Y 1 (-1)
    (s.smooth.of_le (by norm_num)) (s.baseSmooth.of_le (by norm_num)) i k
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at h
  change metric s.X s.Y s.phi i k s.x =
    gram s.X s.Y s.u s.x i k - gram s.X s.Y s.b s.x i k at h
  rw [s.diag, s.base] at h
  unfold component
  rw [← dz_dbar _ _ _ _ (s.smooth_phi.of_le (by norm_num))]
  change metric s.X s.Y s.phi i k s.x = _
  rw [h]
  by_cases he : i = k
  · subst i
    simp [weights]
  · simp [weights, he]

def movingPairing (H V : E → ℂ) :=
  Wedge.metric s.w (ScalarHessian.grad s.X s.Y H s.x) (ScalarHessian.grad s.X s.Y V s.x)

def relativePure (P : E → ℂ) :=
  ∑ i, ∑ k, s.w k * ‖dz (s.X k) (s.Y k) (s.component P i) s.x‖^2

def relativeMixed (P : E → ℂ) :=
  ∑ i, ∑ k, s.w k * ‖dbar (s.X k) (s.Y k) (s.component P i) s.x‖^2

def relativeCurvature (P : E → ℂ) :=
  ∑ k, s.w k * s.contract P (mixedMat s.X s.Y k s.inverseBase s.x)

theorem w_nonneg (k : ι) : 0 ≤ s.w k := (inv_pos.mpr (s.pos k)).le

theorem relativePure_nonneg (P : E → ℂ) : 0 ≤ s.relativePure P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun k _ => mul_nonneg (s.w_nonneg k) (sq_nonneg _)

theorem relativeMixed_phi :
    s.relativeMixed s.phi = Wedge.trace s.a - 2 * Fintype.card ι + Wedge.trace s.w := by
  unfold relativeMixed Wedge.trace
  rw [Finset.sum_comm]
  have ht : 2 * (Fintype.card ι : ℝ) = ∑ _ : ι, (2:ℝ) := by simp [mul_comm]
  rw [ht, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
  · rw [s.dbar_component_phi, ite_eq_left rfl, Complex.norm_real, Real.norm_eq_abs, sq_abs, w]
    have hk := (s.pos k).ne'
    field_simp
    ring
  · intro i _ hi
    simp [s.dbar_component_phi, hi]

private theorem lap_relative_component (i : ι) :
    s.lap (fun z => s.gradientTensor s.phi z i i) =
      2 * ⟪s.component s.phi i s.x, s.component s.F i s.x⟫ +
      (∑ k, s.w k * ‖dz (s.X k) (s.Y k) (s.component s.phi i) s.x‖^2) +
      (∑ k, s.w k * ‖dbar (s.X k) (s.Y k) (s.component s.phi i) s.x‖^2) := by
  have hp := s.smooth_phi.of_le (show (3 : WithTop ℕ∞) ≤ 4 by norm_num)
  simp only [lap, ScalarHessian.lap, gradientTensor, Matrix.of_apply,
    ScalarHessian.diag_norm _ _ (s.smooth_component hp i), s.dz_F, inner_sum,
    ← Complex.real_smul, real_inner_smul_right, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  simp only [mul_left_comm (s.w _) 2]

/-- The exact spatial calculation preceding the curvature estimate. -/
theorem relative_bochner :
    s.lap (s.normSq s.phi) =
      2 * s.normalPairing s.phi s.F + s.relativePure s.phi + s.relativeMixed s.phi +
        s.relativeCurvature s.phi := by
  have ht := s.smooth_gradientTensor (s.smooth_phi.of_le (by norm_num))
  have h : s.lap (s.normSq s.phi) =
      (∑ i, s.lap (fun z => s.gradientTensor s.phi z i i)) + s.relativeCurvature s.phi := by
    unfold normSq lap ScalarHessian.lap ScalarHessian.diag traceBase relativeCurvature contract
    simp only [metric_trace _ _ (ht.mul s.smooth_inverseBase),
      mixedMat_mul_normal _ _ ht s.smooth_inverseBase _ s.inverseBase_eq
        (s.z_inverseBase _) (s.bar_inverseBase _), Matrix.trace_add, Complex.add_re,
      mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => by
      simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, mixedMat_entry _ _ ht,
        Finset.mul_sum]
  rw [h]
  simp only [s.lap_relative_component, Finset.sum_add_distrib, ← Finset.mul_sum]
  rfl

/-- A lower bound on each bisectional matrix at the normal origin.
Only the fixed background potential occurs in this hypothesis. -/
def curvatureLower (R : ℝ) : Prop :=
  ∀ k, (mixedMat s.X s.Y k s.inverseBase s.x + (R:ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef

theorem relativeCurvature_lower {R : ℝ} (hr : s.curvatureLower R) (P : E → ℂ) :
    -(R * Wedge.trace s.w * (s.normSq P s.x).re) ≤ s.relativeCurvature P := by
  have h : (s.gradientTensor P s.x).trace.re = (s.normSq P s.x).re := by
    simp only [normSq, traceBase, s.inverseBase_eq, mul_one]
  unfold relativeCurvature Wedge.trace
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have ht := s.contract_nonneg P (hr k)
  rw [contract, Matrix.mul_add, Matrix.mul_smul, mul_one, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, h] at ht
  unfold contract
  linarith only [mul_nonneg (s.w_nonneg k) ht]

theorem relative_bochner_lower {R : ℝ} (hr : s.curvatureLower R) :
    2*s.normalPairing s.phi s.F - R*Wedge.trace s.w*(s.normSq s.phi s.x).re +
      s.relativePure s.phi + Wedge.trace s.a - 2*Fintype.card ι ≤ s.lap (s.normSq s.phi) := by
  rw [s.relative_bochner, s.relativeMixed_phi]
  have ht : 0 ≤ Wedge.trace s.w := Finset.sum_nonneg fun i _ => s.w_nonneg i
  linarith only [s.relativeCurvature_lower hr s.phi, ht]

variable (H : E → ℂ)

/-- Pure part of the cross term from the exponent H. -/
def pureCross := ∑ i, ∑ k, s.w k * ⟪s.component H k s.x, s.pureTerm s.phi i k⟫

theorem pureCross_sq_le :
    s.pureCross H ^ 2 ≤ (s.movingPairing H H * (s.normSq s.phi s.x).re) *
      s.relativePure s.phi := by
  have h : s.movingPairing H H * (s.normSq s.phi s.x).re =
      ∑ i, ∑ k, (s.w k * ‖s.component H k s.x‖^2) * ‖s.component s.phi i s.x‖^2 := by
    rw [s.normSq_re, Finset.mul_sum]
    simp only [movingPairing, Wedge.metric, real_inner_self_eq_norm_sq, Finset.sum_mul]
    rfl
  rw [h, pureCross, relativePure]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun _ _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (s.w_nonneg k) (sq_nonneg _)) (sq_nonneg _))
    (fun _ _ => Finset.sum_nonneg fun k _ => mul_nonneg (s.w_nonneg k) (sq_nonneg _)) ?_
  intro i _
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun k _ => mul_nonneg (mul_nonneg (s.w_nonneg k) (sq_nonneg _)) (sq_nonneg _))
    (fun k _ => mul_nonneg (s.w_nonneg k) (sq_nonneg _)) ?_
  intro k _
  have hi := pow_le_pow_left₀ (abs_nonneg _)
    (abs_real_inner_le_norm (s.component H k s.x) (s.pureTerm s.phi i k)) 2
  rw [sq_abs] at hi
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left hi (sq_nonneg _)).trans
  simp only [pureTerm, norm_mul, Complex.norm_conj]
  exact le_of_eq (by ring)

theorem movingPairing_gram (V : E → ℂ) :
    s.movingPairing H V ^ 2 ≤ s.movingPairing H H * s.movingPairing V V :=
  Wedge.metric_gram s.w_nonneg _ _

theorem movingPairing_nonneg : 0 ≤ s.movingPairing H H :=
  Wedge.metric_nonneg s.w_nonneg _

theorem normalPairing_moving (V : E → ℂ) :
    s.normalPairing H V ^ 2 ≤ s.movingPairing H H * (s.normSq V s.x).re * Wedge.trace s.a := by
  have h := Wedge.metric_gram (ι := ι) (w := fun _ => 1) (fun _ => zero_le_one)
    (fun i => s.component H i s.x) (fun i => s.component V i s.x)
  simp only [Wedge.metric, one_mul, real_inner_self_eq_norm_sq] at h
  rw [← s.normSq_re H, ← s.normSq_re V] at h
  have hv : 0 ≤ (s.normSq V s.x).re := by
    rw [s.normSq_re]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine h.trans ((mul_le_mul_of_nonneg_right (s.normSq_compare H) hv).trans ?_)
  rw [mul_assoc, mul_comm (Wedge.trace s.a)]
  exact le_rfl

private theorem mixedTerm_sum (k : ι) :
    s.w k * ⟪s.component H k s.x, ∑ i, s.mixedTerm s.phi i k⟫ =
      ⟪s.component H k s.x, s.component s.phi k s.x⟫ -
      s.w k * ⟪s.component H k s.x, s.component s.phi k s.x⟫ := by
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
  · rw [mixedTerm, s.dbar_component_phi, ite_eq_left rfl, Complex.conj_ofReal,
      mul_comm (s.component s.phi _ _), ← Complex.real_smul, real_inner_smul_right, w]
    have hk := (s.pos k).ne'
    field_simp
  · intro i _ hi
    simp [mixedTerm, s.dbar_component_phi, hi]

/-- Exact splitting of the cross term. The diagonal mixed Hessian
produces the difference of the background and moving pairings. -/
theorem movingPairing_normSq_phi :
    s.movingPairing H (s.normSq s.phi) =
      s.pureCross H + (s.normalPairing H s.phi - s.movingPairing H s.phi) := by
  change (∑ k, s.w k * ⟪s.component H k s.x, s.component (s.normSq s.phi) k s.x⟫) = _
  simp only [s.dz_normSq (s.smooth_phi.of_le (by norm_num)), Finset.sum_add_distrib,
    inner_add_right, mul_add, s.mixedTerm_sum, Finset.sum_sub_distrib]
  rw [add_comm]
  congr 1
  · unfold pureCross
    rw [Finset.sum_comm]
    simp only [inner_sum, Finset.mul_sum]

end Kahler.NormalPair
