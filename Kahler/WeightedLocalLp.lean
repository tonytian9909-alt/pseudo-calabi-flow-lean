module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NormNum

/-! # Local integrability from a weighted square norm

Only an almost everywhere upper bound on the exponent is needed.
No positive lower bound on the exponent is required at a pole.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set Filter Topology

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
  {μ : Measure X} {f : X → E} {Ψ : X → ℝ} {U V : Set X}

/-- Removing the weight on V costs at most exp C on the squared norm. -/
theorem memLp_two_of_exp_bound
    (meas : AEStronglyMeasurable f (μ.restrict U))
    (energy : IntegrableOn (fun x => ‖f x‖ ^ 2 * Real.exp (-Ψ x)) U μ)
    (sub : V ⊆ U) {C : ℝ} (bound : ∀ᵐ x ∂μ.restrict V, Ψ x ≤ C) :
    MemLp f 2 (μ.restrict V) ∧
      (∫ x in V, ‖f x‖ ^ 2 ∂μ) ≤
        Real.exp C * ∫ x in V, ‖f x‖ ^ 2 * Real.exp (-Ψ x) ∂μ := by
  have mf := meas.mono_measure (Measure.restrict_mono_set μ sub)
  have rhs := (energy.mono_set sub).const_mul (Real.exp C)
  have cap : ∀ᵐ x ∂μ.restrict V,
      ‖f x‖ ^ 2 ≤ Real.exp C * (‖f x‖ ^ 2 * Real.exp (-Ψ x)) := by
    filter_upwards [bound] with x hx
    rw [mul_left_comm, ← Real.exp_add]
    exact le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp_iff.mpr (sub_nonneg.mpr hx))
  have int : IntegrableOn (fun x => ‖f x‖ ^ 2) V μ :=
    Integrable.mono' rhs (mf.norm.pow 2) (cap.mono fun _ h =>
      (Real.norm_of_nonneg (sq_nonneg _)).trans_le h)
  refine ⟨(memLp_two_iff_integrable_sq_norm mf).mpr int, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono_ae int rhs cap

/-- A locally essentially bounded above exponent suffices to interpret
a weighted L² coefficient as a distribution. -/
theorem locallyIntegrableOn_of_weighted_sq [TopologicalSpace X] [IsLocallyFiniteMeasure μ]
    (meas : AEStronglyMeasurable f (μ.restrict U))
    (energy : IntegrableOn (fun x => ‖f x‖ ^ 2 * Real.exp (-Ψ x)) U μ)
    (upper : ∀ x ∈ U, ∃ V ∈ 𝓝 x, ∃ C : ℝ, ∀ᵐ y ∂μ.restrict V, Ψ y ≤ C) :
    LocallyIntegrableOn f U μ := by
  intro x hx
  obtain ⟨V,hV,C,hC⟩ := upper x hx
  obtain ⟨W,hW,fin⟩ := μ.finiteAt_nhds x
  let T := U ∩ (V ∩ W)
  have sub : T ⊆ V ∩ W := inter_subset_right
  have mt : T ∈ 𝓝[U] x := inter_mem_nhdsWithin U (inter_mem hV hW)
  let : IsFiniteMeasure (μ.restrict T) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono (sub.trans inter_subset_right)).trans_lt fin⟩
  have sq := memLp_two_of_exp_bound meas energy (show T ⊆ U from inter_subset_left)
    (ae_restrict_of_ae_restrict_of_subset (sub.trans inter_subset_left) hC)
  exact ⟨T,mt,sq.1.integrable (by norm_num)⟩

end Kahler
