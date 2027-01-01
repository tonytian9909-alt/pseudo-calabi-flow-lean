module

public import Kahler.L2PositiveCone

/-! # Detecting an essential bound by positive L² tests

The family P only needs to detect the positive cone by pairing.
The upper estimate works with infinite essential suprema.
-/
@[expose] public section
namespace Kahler
open MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
local notation "H" => Lp ℝ 2 μ

theorem l2_pairing_le_sup {v k : H} (hk : 0 ≤ k) :
    ENNReal.ofReal ⟪k,v⟫ ≤ eLpNorm (⇑v) ∞ μ * ENNReal.ofReal (∫ x, k x ∂μ) := by
  have pk := (Lp.coeFn_nonneg _).mpr hk
  have int := (Lp.memLp k).integrable (by norm_num)
  have prod : Integrable (fun x => k x * v x) μ := (Lp.memLp k).integrable_mul (Lp.memLp v)
  rw [L2.inner_def]
  simp only [Real.inner_apply]
  apply le_trans (ENNReal.ofReal_le_ofReal (le_abs_self _))
  apply le_trans (ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs)
  rw [ofReal_integral_eq_lintegral_ofReal prod.abs (ae_of_all _ fun _ => abs_nonneg _),
    ofReal_integral_eq_lintegral_ofReal int pk, eLpNorm_exponent_top (Lp.aestronglyMeasurable _),
    ← lintegral_const_mul'' _ int.aemeasurable.ennreal_ofReal]
  apply lintegral_mono_ae
  filter_upwards [pk,ae_le_eLpNormEssSup (f := ⇑v) (μ := μ)] with x hx h
  rw [abs_mul,abs_of_nonneg hx,ENNReal.ofReal_mul hx,mul_comm]
  rw [Real.eNorm_eq_ofReal_abs] at h
  exact mul_le_mul_of_nonneg_right h zero_le

omit [IsFiniteMeasure μ] in
/-- It suffices to test against an order-determining subset, for
instance the nonnegative images of classical functions by a shift. -/
theorem l2_sup_le_of_pairings {P : H → Prop} {v one : H} {C : ℝ≥0∞}
    (detect : ∀ y : H, (∀ k, P k → 0 ≤ ⟪k,y⟫) → 0 ≤ y)
    (unit : ∀ᵐ x ∂μ, one x = 1) (pos : ∀ k, P k → 0 ≤ k)
    (cap : ∀ k, P k → ENNReal.ofReal |⟪k,v⟫| ≤ C * ENNReal.ofReal (∫ x, k x ∂μ)) :
    eLpNorm (⇑v) ∞ μ ≤ C := by
  by_cases top : C = ∞
  · rw [top]; exact le_top
  have le (k : H) (pk : P k) : |⟪k,v⟫| ≤ ⟪k,C.toReal • one⟫ := by
    have mass : ⟪k,one⟫ = ∫ x, k x ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [unit] with x hx
      rw [Real.inner_apply,hx,mul_one]
    have nn := integral_nonneg_of_ae ((Lp.coeFn_nonneg _).mpr (pos k pk))
    rw [real_inner_smul_right,mass]
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg nn)).mp
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal top]
    exact cap k pk
  have up : v ≤ C.toReal • one := sub_nonneg.mp (detect _ fun k pk => by
    rw [inner_sub_right]; exact sub_nonneg.mpr (abs_le.mp (le k pk)).2)
  have lo : -(C.toReal • one) ≤ v := neg_le_iff_add_nonneg.mpr (detect _ fun k pk => by
    rw [inner_add_right]; exact neg_le_iff_add_nonneg.mp (abs_le.mp (le k pk)).1)
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  apply eLpNormEssSup_le_of_ae_eNorm_bound
  filter_upwards [unit,Lp.coeFn_smul C.toReal one,Lp.coeFn_neg (C.toReal • one),
    (Lp.coeFn_le _ _).mpr up,(Lp.coeFn_le _ _).mpr lo] with x hx sm ng hi low
  rw [ng] at low
  have bd := abs_le.mpr ⟨low,hi⟩
  rw [sm,Pi.smul_apply,smul_eq_mul,hx,mul_one] at bd
  rw [Real.eNorm_eq_ofReal_abs]
  exact (ENNReal.ofReal_le_ofReal bd).trans_eq (ENNReal.ofReal_toReal top)

end Kahler
