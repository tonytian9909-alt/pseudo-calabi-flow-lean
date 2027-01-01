module

public import Kahler.FundamentalVolume
public import Kahler.WeightedLocalLp
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Positivity

/-! # Local integrability of a canonical-bundle coefficient

Use the same volume conversion and determinant cancellation as for
the global estimate. Measurability of the section is initially given
for the metric measure. No uniform ellipticity constant is used.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set Topology
open scoped ComplexOrder

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X]
  {ν : Measure X} {U : Set X} {A : X → Matrix ι ι ℂ}

/-- In a positive metric a null set for the metric volume is also
null in the underlying coordinate domain. -/
theorem restrict_ac_fundamentalVolume
    (meas : AEMeasurable (fun x => (A x).det.re) (ν.restrict U))
    (pos : ∀ᵐ x ∂ν.restrict U, (A x).PosDef) :
    ν.restrict U ≪ fundamentalVolume ν U A := by
  rw [fundamentalVolume_eq (pos.mono fun _ h => h.posSemidef)]
  apply Measure.AbsolutelyContinuous.smul_right _ (by positivity)
  apply withDensity_absolutelyContinuous' meas.ennreal_ofReal
  exact pos.mono fun _ h => (ENNReal.ofReal_pos.mpr (Complex.pos_iff.mp h.det_pos).1).ne'

variable [TopologicalSpace X] [OpensMeasurableSpace X] [IsLocallyFiniteMeasure ν]

/-- An L² section gives a locally integrable coordinate coefficient
as soon as the weight exponent is locally bounded above almost everywhere. -/
theorem locallyIntegrableOn_of_topFormEnergy {E : Type*} [NormedAddCommGroup E]
    {u : X → E} {Ψ : X → ℝ} (op : IsOpen U) (cont : ContinuousOn A U)
    (pos : ∀ x ∈ U, (A x).PosDef)
    (meas : AEStronglyMeasurable u (fundamentalVolume ν U A))
    (energy : Integrable (topFormEnergy A Ψ (fun x => ‖u x‖ ^ 2)) (fundamentalVolume ν U A))
    (upper : ∀ x ∈ U, ∃ V ∈ 𝓝 x, ∃ C : ℝ, ∀ᵐ y ∂ν.restrict V, Ψ y ≤ C) :
    LocallyIntegrableOn u U ν := by
  have d : Continuous (fun M : Matrix ι ι ℂ => M.det.re) := continuous_id.matrix_det.re
  have det : AEMeasurable (fun x => (A x).det.re) (ν.restrict U) :=
    (d.comp_continuousOn cont).aemeasurable op.measurableSet
  have positive := (ae_restrict_mem (μ := ν) op.measurableSet).mono pos
  refine locallyIntegrableOn_of_weighted_sq
    (meas.mono_ac (restrict_ac_fundamentalVolume det positive)) ?_ upper
  rw [fundamentalVolume_eq (positive.mono fun _ h => h.posSemidef)] at energy
  exact (top_form_integral det positive Ψ _).1.mp
    ((integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top).mp energy)

end Kahler
