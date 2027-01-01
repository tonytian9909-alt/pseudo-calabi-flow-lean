module

public import Kahler.PositivePairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Essential supremum estimates with a terminal error

Only a finite smoothing constant for the terminal test is needed.
It drops out of the second comparison, which uses preservation of mass.
-/
@[expose] public section
namespace Kahler
open MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
local notation "H" => Lp ℝ 2 μ

theorem abs_pairing_le_mass {k v : H} {M : ℝ} (hk : 0 ≤ k)
    (cap : ∀ᵐ x ∂μ, |v x| ≤ M) :
    |⟪k,v⟫| ≤ M * ∫ x, k x ∂μ := by
  rw [L2.inner_def]
  simp only [Real.inner_apply]
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_const_mul]
  apply integral_mono_ae ((Lp.memLp k).integrable_mul (Lp.memLp v)).abs
    (((Lp.memLp k).integrable (by norm_num)).const_mul _)
  filter_upwards [(Lp.coeFn_nonneg _).mpr hk,cap] with x hx hy
  rw [Pi.mul_apply,abs_mul,abs_of_nonneg hx,mul_comm]
  exact mul_le_mul_of_nonneg_right hy hx

theorem abs_pairing_le_of_test_bound {k v : H} {M : ℝ}
    (hk : 0 ≤ k) (cap : ∀ᵐ x ∂μ, k x ≤ M) :
    |⟪k,v⟫| ≤ M * ∫ x, |v x| ∂μ := by
  rw [L2.inner_def]
  simp only [Real.inner_apply]
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_const_mul]
  apply integral_mono_ae ((Lp.memLp k).integrable_mul (Lp.memLp v)).abs
    (((Lp.memLp v).integrable (by norm_num)).abs.const_mul _)
  filter_upwards [(Lp.coeFn_nonneg _).mpr hk,cap] with x hx hy
  rw [Pi.mul_apply,abs_mul,abs_of_nonneg hx]
  exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)

/-- A bound with a positive terminal test of the same mass. Neither
boundedness nor positivity of z is assumed. The terminal smoothing
factor D need not be uniform in the geometry. -/
theorem l2_sup_absorb {P : H → Prop} {one z : H} {A θ D : ℝ}
    (detect : ∀ y : H, (∀ k, P k → 0 ≤ ⟪k,y⟫) → 0 ≤ y)
    (unit : ∀ᵐ x ∂μ, one x = 1) (pos : ∀ k, P k → 0 ≤ k)
    (ha : 0 ≤ A) (hp : 0 ≤ θ)
    (step : ∀ k, P k → ∃ y : H, 0 ≤ y ∧
      (∫ x, y x ∂μ) = (∫ x, k x ∂μ) ∧
      ‖y‖ ≤ D * (∫ x, k x ∂μ) ∧
      |⟪k,z⟫| ≤ A * (∫ x, k x ∂μ) + θ * |⟪y,z⟫|) :
    ∃ Z : ℝ, 0 ≤ Z ∧ eLpNorm (⇑z) ∞ μ = ENNReal.ofReal Z ∧ (1-θ)*Z ≤ A := by
  let S := eLpNorm (⇑z) ∞ μ
  have bound {B : ℝ} (hb : 0 ≤ B)
      (h : ∀ k, P k → |⟪k,z⟫| ≤ B * (∫ x, k x ∂μ)) : S ≤ ENNReal.ofReal B := by
    apply l2_sup_le_of_pairings detect unit pos
    intro k hk
    rw [← ENNReal.ofReal_mul hb]
    exact ENNReal.ofReal_le_ofReal (h k hk)
  let T := ‖z‖
  have nn : 0 ≤ T := norm_nonneg _
  have fin : S ≠ ∞ := by
    suffices S ≤ ENNReal.ofReal (A + θ * (|D| * T)) from
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top this
    apply bound (add_nonneg ha (mul_nonneg hp (mul_nonneg (abs_nonneg _) nn)))
    intro k hk
    obtain ⟨y,_,_,cap,le⟩ := step k hk
    have m := integral_nonneg_of_ae ((Lp.coeFn_nonneg _).mpr (pos k hk))
    have cmp := (abs_real_inner_le_norm y z).trans (mul_le_mul_of_nonneg_right
      (cap.trans (mul_le_mul_of_nonneg_right (le_abs_self D) m)) nn)
    exact le.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left cmp hp)).trans_eq
      (by dsimp [T]; ring))
  have eq := ENNReal.ofReal_toReal fin
  have bd : ∀ᵐ x ∂μ, |z x| ≤ S.toReal := by
    filter_upwards [ae_le_eLpNormEssSup (μ := μ) (f := ⇑z)] with x hx
    have le : ‖z x‖ₑ ≤ ENNReal.ofReal S.toReal :=
      (hx.trans eLpNormEssSup_le_eLpNorm_top).trans_eq eq.symm
    rwa [Real.eNorm_eq_ofReal_abs,ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at le
  refine ⟨S.toReal,ENNReal.toReal_nonneg,eq.symm,?_⟩
  have nz : 0 ≤ A + θ * S.toReal := add_nonneg ha (mul_nonneg hp ENNReal.toReal_nonneg)
  have cap : S ≤ ENNReal.ofReal (A + θ * S.toReal) := by
    apply bound nz
    intro k hk
    obtain ⟨y,hy,mass,_,le⟩ := step k hk
    have last := abs_pairing_le_mass hy bd
    rw [mass] at last
    rw [add_mul,mul_assoc θ]
    exact le.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left last hp))
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top cap
  rw [ENNReal.toReal_ofReal nz] at h
  linarith only [h]

end Kahler
