module

public import Kahler.LocalDensity
import Mathlib.Tactic.Linarith

/-! # Two estimates for a heat increment

The heat output q may be any continuous function satisfying the indicated
estimate. Only the pairing uses the support of the initial datum z.
The source estimate transfers one of the two density factors to ν.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X] [BorelSpace X]
  {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {F z q V : X → ℝ} {B M : ℝ} {A : Set X}

private theorem integrable_cont {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- A quarter of the squared norm on the support suffices to retain
half of the pairing with the initial datum. -/
theorem heat_pairing (hF : Continuous F)
    (hν : ν = μ.withDensity (fun x => ENNReal.ofReal (Real.exp (F x))))
    (hf : ∀ x, F x ≤ B) (hm : 0 < M) (ha : MeasurableSet A)
    (hi : IntegrableOn (fun x => (V x)⁻¹) A μ)
    (small : (∫ x in A, (V x)⁻¹ ∂μ) ≤ (4 * Real.exp B * M)⁻¹)
    (hz : Continuous z) (hq : Continuous q) (supp : Function.support z ⊆ A)
    (low : ∀ x, q x ^ 2 ≤ (M * ∫ y, z y ^ 2 ∂ν) * (V x)⁻¹) :
    (∫ x, z x ^ 2 ∂ν) ≤ 2 * (∫ x, (z x - q x) * z x ∂ν) := by
  let Z := ∫ x, z x ^ 2 ∂ν
  have nn : 0 ≤ Z := integral_nonneg fun _ => sq_nonneg _
  have he : 0 < 4 * Real.exp B := mul_pos (by norm_num) (Real.exp_pos B)
  have quarter : 4 * (∫ x in A, q x ^ 2 ∂ν) ≤ Z := by
    have transfer := setIntegral_exp_density_le (g := fun x => q x ^ 2) hF hν ha
      (fun x _ => hf x) (hq.pow 2) (fun _ _ => sq_nonneg _)
    have cmp := setIntegral_mono_on (integrable_cont (hq.pow 2)).integrableOn
      (hi.integrable.const_mul (M * Z)) ha (fun x _ => low x)
    rw [integral_const_mul] at cmp
    calc
      _ ≤ 4 * (Real.exp B * ∫ x in A, q x ^ 2 ∂μ) :=
        mul_le_mul_of_nonneg_left transfer (by norm_num)
      _ ≤ 4 * Real.exp B * (M * Z * (4 * Real.exp B * M)⁻¹) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (cmp.trans (mul_le_mul_of_nonneg_left small (mul_nonneg hm.le nn))) he.le
      _ = Z := by
        rw [← mul_assoc, ← mul_assoc, mul_right_comm, mul_inv_cancel₀ (mul_pos he hm).ne',
          one_mul]
  have off (x) (hx : x ∉ A) : z x = 0 :=
    Function.notMem_support.mp (mt (@supp x) hx)
  have pair : IntegrableOn (fun x => (z x - q x) * z x) A ν :=
    (integrable_cont ((hz.sub hq).mul hz)).integrableOn
  have sq : IntegrableOn (fun x => q x ^ 2) A ν :=
    (integrable_cont (hq.pow 2)).integrableOn
  have cmp : (∫ x in A, 3 * z x ^ 2 ∂ν) ≤
      ∫ x in A, 4 * ((z x - q x) * z x + q x ^ 2) ∂ν :=
    setIntegral_mono_on ((integrable_cont (hz.pow 2)).const_mul 3).integrableOn
      ((pair.integrable.add sq.integrable).const_mul 4) ha fun x _ => by
        linarith only [sq_nonneg (z x - 2 * q x)]
  rw [integral_const_mul, integral_const_mul, integral_add pair sq,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [off x hx]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [off x hx])] at cmp
  unfold Z at quarter
  linarith only [quarter, cmp]

omit [IsFiniteMeasure μ] in
/-- Squaring the source costs one upper density factor, since the
contraction is measured in ν. -/
theorem heat_source_sq (hF : Continuous F)
    (hν : ν = μ.withDensity (fun x => ENNReal.ofReal (Real.exp (F x))))
    (hf : ∀ x, F x ≤ B) (hz : Continuous z) (hq : Continuous q)
    (contract : (∫ x, q x ^ 2 ∂ν) ≤ ∫ x, z x ^ 2 ∂ν) :
    (∫ x, (Real.exp (F x) * (z x - q x)) ^ 2 ∂μ) ≤
      4 * Real.exp B * ∫ x, z x ^ 2 ∂ν := by
  have iz : Integrable (fun x => z x ^ 2) ν := integrable_cont (hz.pow 2)
  have iq : Integrable (fun x => q x ^ 2) ν := integrable_cont (hq.pow 2)
  calc
    _ = ∫ x, Real.exp (F x) * (z x - q x) ^ 2 ∂ν := by
      rw [hν, integral_exp_density hF]
      simp only [mul_pow]
      simp only [sq, mul_assoc]
    _ ≤ ∫ x, Real.exp B * (2 * (z x ^ 2 + q x ^ 2)) ∂ν := by
      refine integral_mono (integrable_cont (hF.rexp.mul ((hz.sub hq).pow 2)))
        (((iz.add iq).const_mul 2).const_mul _) ?_
      intro x
      exact mul_le_mul (Real.exp_le_exp.mpr (hf x))
        (by linarith only [sq_nonneg (z x + q x)]) (sq_nonneg _) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [integral_const_mul, integral_const_mul, integral_add iz iq]
      linarith only [mul_le_mul_of_nonneg_left contract (Real.exp_pos B).le]

end Kahler
