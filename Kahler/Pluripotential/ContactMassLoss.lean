module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The cost of lowering an obstacle

Tian–Zheng, arXiv:2612.44063v1, §5.4.1, pp. 60–61, after Claim 5.18.
The loss is at most the height of the obstacle change times the mass of
the exceptional set. In the envelope application U = P₀ and V = P.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  {U V : X → ℝ} {F : Set X} {t : ℝ}

/-- Only the part where the difference is positive needs to be localized. -/
theorem contact_gap_le_indicator (gap : ∀ x, U x - V x ≤ t)
    (off : μ ({x | V x < U x} \ F) = 0) :
    (fun x => U x - V x) ≤ᵐ[μ] F.indicator (fun _ => t) := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp off] with x hx
  by_cases mem : x ∈ F
  · rw [indicator_of_mem mem]
    exact gap x
  rw [indicator_of_notMem mem]
  exact sub_nonpos.mpr (le_of_not_gt fun h => hx ⟨h,mem⟩)

/-- For ordered obstacles the difference is integrable even if the two
obstacles are not. Only the mass of F has to be finite. -/
theorem contact_mass_loss_of_nonneg (fin : μ F ≠ ⊤) (hF : MeasurableSet F)
    (meas : AEStronglyMeasurable (fun x => U x - V x) μ) (le : V ≤ U)
    (gap : ∀ x, U x - V x ≤ t) (off : μ ({x | V x < U x} \ F) = 0) :
    Integrable (fun x => U x - V x) μ ∧
      (∫ x, U x - V x ∂μ) = (∫ x in F, U x - V x ∂μ) ∧
      (∫ x in F, U x - V x ∂μ) ≤ t * μ.real F := by
  have major : Integrable (F.indicator (fun _ => t)) μ :=
    (integrable_indicator_iff hF).mpr (integrableOn_const fin)
  have bound := contact_gap_le_indicator μ gap off
  have nonneg : 0 ≤ᵐ[μ] fun x => U x - V x := ae_of_all _ fun x => sub_nonneg.mpr (le x)
  have int := major.mono_nonneg meas nonneg bound
  refine ⟨int,?_,?_⟩
  · rw [← integral_indicator hF]
    apply integral_congr_ae
    filter_upwards [bound, nonneg] with x hx hn
    by_cases mem : x ∈ F
    · exact (indicator_of_mem mem (fun x => U x - V x)).symm
    rw [indicator_of_notMem mem] at hx ⊢
    exact le_antisymm hx hn
  · refine (setIntegral_mono_on int.integrableOn (integrableOn_const fin)
      hF (fun x _ => gap x)).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm]

/-- Even for unordered obstacles the positive loss is integrable under
mere measurability of the gap. No bound is needed on its negative part. -/
theorem contact_mass_loss_posPart (fin : μ F ≠ ⊤) (ht : 0 ≤ t) (hF : MeasurableSet F)
    (meas : AEStronglyMeasurable (fun x => U x - V x) μ)
    (gap : ∀ x, U x - V x ≤ t) (off : μ ({x | V x < U x} \ F) = 0) :
    Integrable (fun x => max (U x - V x) 0) μ ∧
      (∫ x, max (U x - V x) 0 ∂μ) ≤ t * μ.real F := by
  have major : Integrable (F.indicator (fun _ => t)) μ :=
    (integrable_indicator_iff hF).mpr (integrableOn_const fin)
  have bound : (fun x => max (U x - V x) 0) ≤ᵐ[μ] F.indicator (fun _ => t) := by
    filter_upwards [contact_gap_le_indicator μ gap off] with x hx
    exact max_le hx (indicator_nonneg (fun _ _ => ht) x)
  have int := major.mono_nonneg (meas.sup aestronglyMeasurable_const)
    (ae_of_all _ fun _ => le_max_right _ _) bound
  refine ⟨int,(integral_mono_ae int major bound).trans_eq ?_⟩
  rw [integral_indicator_const t hF, smul_eq_mul, mul_comm]

/-- The one-sided estimate also holds for signed gaps. Without a
measurability or lower bound hypothesis it asserts no integrability.
Use `contact_mass_loss_of_nonneg` for the full envelope conclusion. -/
theorem contact_mass_loss [IsFiniteMeasure μ] (ht : 0 ≤ t) (hF : MeasurableSet F)
    (gap : ∀ x, U x - V x ≤ t) (off : μ ({x | V x < U x} \ F) = 0) :
    (∫ x, U x - V x ∂μ) ≤ t * μ.real F := by
  by_cases int : Integrable (fun x => U x - V x) μ
  · obtain ⟨pos,cost⟩ := contact_mass_loss_posPart μ (measure_ne_top _ _) ht hF
      int.aestronglyMeasurable gap off
    exact (integral_mono int pos (fun _ => le_max_left _ _)).trans cost
  rw [integral_undef int]
  exact mul_nonneg ht measureReal_nonneg

end Kahler
