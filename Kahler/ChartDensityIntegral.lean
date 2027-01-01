module

public import Kahler.CoverVolume
import Kahler.Pluripotential.ContactWedgeIntegral

/-! # Total density on a chart subset

Use the original Haar unit of the chart. Finiteness comes from the
global volume, even if the coordinate region has infinite Haar mass.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Countable κ]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  {a : ComplexCover ι κ X}

theorem integral_density_on (g : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    {i : κ} {U : Set (ι → ℂ)} (meas : MeasurableSet U) (sub : U ⊆ (a.e i).source) :
    IntegrableOn (g.density i) U ν ∧
      (∫ z in U, g.density i z ∂ν) = (g.volume ν).real (a.e i '' U) := by
  have hi := (g.integrableOn_density ν i).mono_set sub
  have hm : MeasurableSet (a.e i '' U) := by
    rw [(a.e i).image_eq_target_inter_inv_preimage sub]
    exact chart_preimage_measurable (a.e i).symm meas
  have inc : a.e i '' U ⊆ (a.e i).target :=
    image_subset_iff.mpr fun _ hz => (a.e i).map_source (sub hz)
  have hn : 0 ≤ᵐ[ν.restrict U] g.density i :=
    ae_restrict_of_forall_mem meas fun z hz => (g.density_pos i z (sub hz)).le
  refine ⟨hi,?_⟩
  rw [measureReal_def,g.volume_apply ν i hm inc,inter_comm,(a.e i).injOn.preimage_image_inter sub,
    ← ofReal_integral_eq_lintegral_ofReal hi hn, ENNReal.toReal_ofReal (integral_nonneg_of_ae hn)]

end Kahler.ComplexCover.Potential
