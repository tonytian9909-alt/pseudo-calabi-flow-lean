module

public import Kahler.LogDet
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Abel

/-! # Secants of the logarithmic determinant

The coefficient multiplying the increment of the matrix is the average
of the inverse matrices along the chord. Both endpoints need to be
positive definite, but the matrices need not commute.
-/
@[expose] public section
noncomputable section
namespace Kahler.MatrixCalculus
open Matrix Set MeasureTheory
open scoped ComplexOrder Matrix.Norms.Operator

variable {ι : Type*} {A B C D : Matrix ι ι ℂ} {t : ℝ}

def chord (A B : Matrix ι ι ℂ) (t : ℝ) := A + t • (B - A)

theorem chord_weights (A B : Matrix ι ι ℂ) (t : ℝ) :
    chord A B t = (1 - t) • A + t • B := by
  rw [chord, smul_sub, sub_smul, one_smul]
  abel

theorem chord_pos (ha : A.PosDef) (hb : B.PosDef) (ht : t ∈ Icc 0 1) :
    (chord A B t).PosDef := by
  rw [chord_weights]
  rcases ht.2.eq_or_lt with e | h
  · simpa only [e, sub_self, zero_smul, zero_add, one_smul] using hb
  exact (ha.smul (sub_pos.mpr h)).add_posSemidef (hb.posSemidef.smul ht.1)

variable [Fintype ι] [DecidableEq ι]

/-- The averaged coefficient in the logarithmic secant. -/
def meanInverse (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∫ t in (0:ℝ)..1, (chord A B t)⁻¹

omit [DecidableEq ι] in
theorem chord_smooth (A B : Matrix ι ι ℂ) (t : ℝ) :
    ContDiffAt ℝ 1 (chord A B) t :=
  contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)

theorem chord_inverse_continuous (ha : A.PosDef) (hb : B.PosDef) :
    ContinuousOn (fun t => (chord A B t)⁻¹) (uIcc 0 1) := by
  rw [uIcc_of_le zero_le_one]
  intro t ht
  exact (contDiff_inv (chord_smooth A B t)
    (isUnit_iff_ne_zero.mpr (chord_pos ha hb ht).det_pos.ne')).continuousAt.continuousWithinAt

theorem chord_log_deriv (ha : A.PosDef) (hb : B.PosDef) (ht : t ∈ Icc 0 1) :
    HasDerivAt (logDet (chord A B)) (((chord A B t)⁻¹ * (B - A)).trace) t := by
  have hu := Complex.mem_slitPlane_iff.mpr
    (.inl (Complex.pos_iff.mp (chord_pos ha hb ht).det_pos).1)
  have h := chord_smooth A B t
  have hc : HasDerivAt (chord A B) (B - A) t := by
    simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const (B - A)).const_add A
  have d : fderiv ℝ (chord A B) t 1 = B - A := hc.deriv
  have e := ((contDiff_logDet h hu).differentiableAt one_ne_zero).hasFDerivAt.hasDerivAt
  rwa [logDet_fderiv h hu, d] at e

theorem log_det_secant (ha : A.PosDef) (hb : B.PosDef) :
    Complex.log B.det - Complex.log A.det = (meanInverse A B * (B - A)).trace := by
  let L := ((traceLinearMap ι ℝ ℂ).comp (LinearMap.mulRight ℝ (B - A))).toContinuousLinearMap
  have hc := chord_inverse_continuous ha hb
  have i : IntervalIntegrable (fun t => L (chord A B t)⁻¹) volume 0 1 :=
    (L.continuous.comp_continuousOn hc).intervalIntegrable
  have d (t : ℝ) (ht : t ∈ uIcc 0 1) :
      HasDerivAt (logDet (chord A B)) (L (chord A B t)⁻¹) t :=
    chord_log_deriv ha hb (by rwa [uIcc_of_le zero_le_one] at ht)
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt d i
  have e : chord A B 1 = B := by rw [chord_weights, sub_self, zero_smul, zero_add, one_smul]
  have z : chord A B 0 = A := by rw [chord, zero_smul, add_zero]
  unfold logDet at eq
  rw [e, z] at eq
  exact eq.symm.trans (L.intervalIntegral_comp_comm hc.intervalIntegrable)

theorem log_det_re (ha : A.PosDef) :
    (Complex.log A.det).re = Real.log A.det.re := by
  have hp := Complex.pos_iff.mp ha.det_pos
  have e : (A.det.re : ℂ) = A.det := Complex.ext rfl hp.2
  rw [Complex.log_re, ← e, Complex.norm_of_nonneg hp.1.le, Complex.ofReal_re]

/-- Real version for the determinant of a positive Hermitian form. -/
theorem log_det_secant_real (ha : A.PosDef) (hb : B.PosDef) :
    Real.log B.det.re - Real.log A.det.re = (meanInverse A B * (B - A)).trace.re := by
  rw [← log_det_re hb, ← log_det_re ha, ← Complex.sub_re, log_det_secant ha hb]

theorem norm_inv_difference (ha : A.PosDef) (hb : B.PosDef) {K : ℝ}
    (h₁ : ‖A⁻¹‖ ≤ K) (h₂ : ‖B⁻¹‖ ≤ K) :
    ‖A⁻¹ - B⁻¹‖ ≤ K^2 * ‖A - B‖ := by
  rw [Matrix.inv_sub_inv (iff_of_true ha.isUnit hb.isUnit)]
  have hK := (norm_nonneg _).trans h₁
  calc
    _ ≤ ‖A⁻¹ * (B - A)‖ * ‖B⁻¹‖ := norm_mul_le _ _
    _ ≤ (K * ‖B - A‖) * K := mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))) h₂
      (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))
    _ = _ := by rw [norm_sub_rev, sq, mul_right_comm]

theorem norm_chord_difference (ht : t ∈ Icc 0 1) {R : ℝ}
    (hac : ‖A - C‖ ≤ R) (hbd : ‖B - D‖ ≤ R) :
    ‖chord A B t - chord C D t‖ ≤ R := by
  rw [chord_weights, chord_weights, add_sub_add_comm, ← smul_sub, ← smul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
  apply (add_le_add (mul_le_mul_of_nonneg_left hac (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hbd ht.1)).trans
  rw [← add_mul, sub_add_cancel, one_mul]

/-- The same Hölder exponent as that of the endpoint metrics works for
the averaged coefficients, uniformly in the displacement. -/
theorem meanInverse_difference (ha : A.PosDef) (hb : B.PosDef)
    (hc : C.PosDef) (hd : D.PosDef) {K R : ℝ}
    (h₁ : ∀ t ∈ Icc (0:ℝ) 1, ‖(chord A B t)⁻¹‖ ≤ K)
    (h₂ : ∀ t ∈ Icc (0:ℝ) 1, ‖(chord C D t)⁻¹‖ ≤ K)
    (hac : ‖A - C‖ ≤ R) (hbd : ‖B - D‖ ≤ R) :
    ‖meanInverse A B - meanInverse C D‖ ≤ K^2 * R := by
  unfold meanInverse
  rw [← intervalIntegral.integral_sub (chord_inverse_continuous ha hb).intervalIntegrable
    (chord_inverse_continuous hc hd).intervalIntegrable]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K^2 * R) ?_).trans ?_
  · intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    have ht' := Ioc_subset_Icc_self ht
    exact (norm_inv_difference (chord_pos ha hb ht') (chord_pos hc hd ht')
      (h₁ t ht') (h₂ t ht')).trans (mul_le_mul_of_nonneg_left
        (norm_chord_difference ht' hac hbd) (sq_nonneg _))
  · simp

end Kahler.MatrixCalculus
