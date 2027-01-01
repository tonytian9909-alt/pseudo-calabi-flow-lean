module

public import Kahler.WeightedProbability
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! # Weighted errors and holomorphic quotients

The identity in Tian–Zheng (3.21) only needs to hold almost everywhere
for the original measure. In (3.24) the error and the test energy are
divided by the same positive mass.
-/
@[expose] public section
namespace Kahler
open MeasureTheory

variable {X : Type*} [MeasurableSpace X]

/-- Transfer in the reverse direction to `weightMeasure_transfer`. The
product with the density suffices to establish integrability. -/
theorem weightMeasure_of_product {μ : Measure X} {w f : X → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hi : Integrable w μ)
    (int : Integrable (fun x => f x * w x) μ) :
    Integrable f (weightMeasure μ w) ∧
      (∫ x, f x ∂weightMeasure μ w) = ∫ x, f x * w x ∂μ := by
  have meas := hi.aemeasurable.ennreal_ofReal
  have fin := ae_of_all μ fun x => ENNReal.ofReal_lt_top (r := w x)
  have eq (x : X) : (ENNReal.ofReal (w x)).toReal • f x = f x * w x := by
    rw [ENNReal.toReal_ofReal (hw x), smul_eq_mul, mul_comm]
  rw [weightMeasure, integrable_withDensity_iff_integrable_smul₀' meas fin,
    integral_withDensity_eq_integral_toReal_smul₀ meas fin]
  simpa only [eq, and_true] using int

/-- From the weighted estimate for the numerator to the normalized
quotient estimate and its L² membership. No measurability or finiteness
of the singular weight by itself is needed. -/
theorem quotient_transfer [TopologicalSpace X] [CompactSpace X] [BorelSpace X]
    {μ : Measure X} {w ρ z g : X → ℝ} {h f : X → ℂ} {K : ℝ}
    (hz : Continuous z) (hg : Continuous g)
    (hf : AEStronglyMeasurable f μ) (hh : AEStronglyMeasurable h μ)
    (nn : ∀ x, 0 ≤ w x) (hi : Integrable w μ) (pos : 0 < ∫ x, w x ∂μ)
    (nz : ∀ᵐ x ∂μ, h x ≠ 0) (eq : ∀ᵐ x ∂μ, ‖h x‖^2 * ρ x = w x)
    (int : Integrable (fun x => ‖h x * (z x : ℂ) - f x‖^2 * ρ x) μ)
    (le : (∫ x, ‖h x * (z x : ℂ) - f x‖^2 * ρ x ∂μ) ≤ K * ∫ x, g x ^ 2 * w x ∂μ) :
    let ν := weightMeasure μ (fun x => w x / (∫ y, w y ∂μ))
    MemLp (fun x => f x / h x) 2 ν ∧
      (∫ x, ‖(z x : ℂ) - f x / h x‖^2 ∂ν) ≤ K * ∫ x, g x ^ 2 ∂ν := by
  intro ν
  let I := ∫ x, w x ∂μ
  let δ (x : X) := (z x : ℂ) - f x / h x
  have hn (x : X) : 0 ≤ w x / I := div_nonneg (nn x) pos.le
  have unit : (∫ x, w x / I ∂μ) = 1 := by rw [integral_div]; exact div_self pos.ne'
  let _ : IsProbabilityMeasure ν := weightMeasure_probability hn (hi.div_const I) unit
  have product : (fun x => ‖δ x‖^2 * (w x / I)) =ᵐ[μ]
      (fun x => ‖h x * (z x : ℂ) - f x‖^2 * ρ x / I) := by
    filter_upwards [nz, eq] with x hx he
    have factor : h x * (z x : ℂ) - f x = h x * δ x := by
      rw [show δ x = (z x : ℂ) - f x / h x from rfl, mul_sub, mul_div_cancel₀ _ hx]
    rw [factor, norm_mul, mul_pow, ← he]
    ring
  obtain ⟨sq, err⟩ := weightMeasure_of_product (f := fun x => ‖δ x‖^2)
    hn (hi.div_const I) ((int.div_const I).congr product.symm)
  have cz : Continuous (fun x => (z x : ℂ)) := Complex.continuous_ofReal.comp hz
  have zm : MemLp (fun x => (z x : ℂ)) 2 ν :=
    cz.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have meas : AEStronglyMeasurable δ ν :=
    zm.aestronglyMeasurable.sub ((hf.aemeasurable.div hh.aemeasurable).aestronglyMeasurable.mono_ac
      (withDensity_absolutelyContinuous _ _))
  have dm : MemLp δ 2 ν := (memLp_two_iff_integrable_sq_norm meas).mpr sq
  constructor
  · simpa only [Pi.sub_def, δ, sub_sub_cancel] using zm.sub dm
  · have test : Integrable (fun x => g x ^ 2) ν :=
      (hg.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have energy := (weightMeasure_transfer (f := fun x => g x ^ 2) hn (hi.div_const I)
      (hg.pow 2).measurable test).2
    change (∫ x, ‖δ x‖^2 ∂ν) ≤ _
    rw [err, integral_congr_ae product, integral_div, ← energy]
    simp_rw [← mul_div_assoc, integral_div]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right le pos.le

end Kahler
