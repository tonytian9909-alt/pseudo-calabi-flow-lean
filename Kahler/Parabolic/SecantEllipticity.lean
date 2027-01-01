module

public import Kahler.Parabolic.LogDetSecant
import Mathlib.Tactic.Abel

/-! # Ellipticity of a logarithmic determinant secant

Comparison is in Hermitian form order. A common pair of bounds for
the original matrices gives the reversed inverse bounds on the entire
segment and hence on the averaged principal symbol.
-/
@[expose] public section
noncomputable section
namespace Kahler.MatrixCalculus
open Matrix MeasureTheory Set
open scoped ComplexOrder Matrix.Norms.Operator

variable {ι : Type*} {A B P Q : Matrix ι ι ℂ} {t : ℝ}

theorem chord_psd (ha : A.PosSemidef) (hb : B.PosSemidef) (ht : t ∈ Icc 0 1) :
    (chord A B t).PosSemidef := by
  rw [chord_weights]
  exact (ha.smul (sub_nonneg.mpr ht.2)).add (hb.smul ht.1)

theorem chord_sub_lower (ha : (A - P).PosSemidef) (hb : (B - P).PosSemidef)
    (ht : t ∈ Icc 0 1) : (chord A B t - P).PosSemidef := by
  have e : chord A B t - P = chord (A - P) (B - P) t := by
    rw [chord, chord, sub_sub_sub_cancel_right]
    abel
  rw [e]
  exact chord_psd ha hb ht

theorem chord_sub_upper (ha : (Q - A).PosSemidef) (hb : (Q - B).PosSemidef)
    (ht : t ∈ Icc 0 1) : (Q - chord A B t).PosSemidef := by
  have e : Q - chord A B t = chord (Q - A) (Q - B) t := by
    rw [chord, chord, sub_sub_sub_cancel_left, ← neg_sub B A, smul_neg]
    abel
  rw [e]
  exact chord_psd ha hb ht

variable [Fintype ι] [DecidableEq ι]

/-- Integration preserves form positivity. The test vector is fixed
before moving the continuous linear functional under the integral. -/
theorem integral_psd {g : ℝ → Matrix ι ι ℂ} (hi : ContinuousOn g (uIcc 0 1))
    (h : ∀ s ∈ Icc (0:ℝ) 1, (g s).PosSemidef) :
    (∫ s in (0:ℝ)..1, g s).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec_of_complex.mpr fun v => ?_
  let q : Matrix ι ι ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M => star v ⬝ᵥ M *ᵥ v
      map_add' := by intros; rw [add_mulVec, dotProduct_add]
      map_smul' := by intros; rw [smul_mulVec, dotProduct_smul]; rfl }
  change 0 ≤ q.toContinuousLinearMap (∫ s in (0:ℝ)..1, g s)
  erw [← q.toContinuousLinearMap.intervalIntegral_comp_comm (μ := volume) hi.intervalIntegrable,
    intervalIntegral.integral_of_le zero_le_one]
  exact integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs =>
    (h s (Ioc_subset_Icc_self hs)).dotProduct_mulVec_nonneg v)

/-- Complete the square to reverse the order of two inverses. -/
theorem inv_sub_psd (ha : A.PosDef) (hb : B.PosDef) (h : (B - A).PosSemidef) :
    (A⁻¹ - B⁻¹).PosSemidef := by
  have e := (h.mul_mul_conjTranspose_same B⁻¹).add
    (ha.posSemidef.mul_mul_conjTranspose_same (A⁻¹ - B⁻¹))
  rw [conjTranspose_sub, ha.inv.isHermitian.eq, hb.inv.isHermitian.eq,
    mul_sub, Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hb.det_pos.ne'),
    sub_mul, one_mul, sub_mul, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr ha.det_pos.ne'),
    sub_mul, one_mul, mul_sub, Matrix.mul_assoc B⁻¹ A A⁻¹, Matrix.mul_nonsing_inv A
      (isUnit_iff_ne_zero.mpr ha.det_pos.ne'), mul_one] at e
  convert e using 1
  abel

theorem meanInverse_upper (ha : A.PosDef) (hb : B.PosDef) (hp : P.PosDef)
    (h₁ : (A - P).PosSemidef) (h₂ : (B - P).PosSemidef) :
    (P⁻¹ - meanInverse A B).PosSemidef := by
  have e := integral_psd (continuousOn_const (c := P⁻¹) |>.sub
    (chord_inverse_continuous ha hb))
    fun _ ht => inv_sub_psd hp (chord_pos ha hb ht) (chord_sub_lower h₁ h₂ ht)
  erw [intervalIntegral.integral_sub (μ := volume) (intervalIntegrable_const (c := P⁻¹))
    (chord_inverse_continuous ha hb).intervalIntegrable, intervalIntegral.integral_const,
    sub_zero, one_smul] at e
  exact e

theorem meanInverse_lower (ha : A.PosDef) (hb : B.PosDef) (hq : Q.PosDef)
    (h₁ : (Q - A).PosSemidef) (h₂ : (Q - B).PosSemidef) :
    (meanInverse A B - Q⁻¹).PosSemidef := by
  have e := integral_psd ((chord_inverse_continuous ha hb).sub
    (continuousOn_const (c := Q⁻¹)))
    fun _ ht => inv_sub_psd (chord_pos ha hb ht) hq (chord_sub_upper h₁ h₂ ht)
  erw [intervalIntegral.integral_sub (μ := volume) (chord_inverse_continuous ha hb).intervalIntegrable
    (intervalIntegrable_const (c := Q⁻¹)), intervalIntegral.integral_const, sub_zero, one_smul] at e
  exact e

end Kahler.MatrixCalculus
