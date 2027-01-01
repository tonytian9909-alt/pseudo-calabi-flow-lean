module

public import Kahler.ChartArea
public import Mathlib.MeasureTheory.Function.L2Space
import Kahler.VolumeUnits

/-! # Pulling a background L² class into a chart

The chart is only required to be measurable on the region in use. Its
pushforward measure is dominated by background probability with factor
equal to the background mass divided by a lower density bound.
-/

@[expose] public section
namespace Kahler
open MeasureTheory Set
open scoped ENNReal

/-- Pullback through an a.e. measurable map with bounded compression.
Change measure first, then use the isometry for the pushforward. -/
theorem exists_Lp_pull_of_map_le {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    {μ : Measure Y} {ρ : Measure X} {e : Y → X} (meas : AEMeasurable e μ)
    {c : ℝ≥0∞} (hc : c ≠ ∞) (dom : μ.map e ≤ c • ρ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ P : Lp ℝ p ρ →L[ℝ] Lp ℝ p μ, ∀ f, P f =ᵐ[μ] (⇑f ∘ e) := by
  have mp : MeasurePreserving (meas.mk e) μ (μ.map e) :=
    ⟨meas.measurable_mk, Measure.map_congr meas.ae_eq_mk.symm⟩
  let J : Lp ℝ p ρ →L[ℝ] Lp ℝ p (μ.map e) := Lp.LpToLpOfMeasureLeSMul hc dom
  refine ⟨(Lp.compMeasurePreservingₗᵢ ℝ _ mp).toContinuousLinearMap.comp J, fun f => ?_⟩
  have eq : J f =ᵐ[μ.map e] f := Lp.coeFn_LpToLpOfMeasureLeSMul hc dom f
  refine (Lp.coeFn_compMeasurePreserving (J f) mp).trans ?_
  filter_upwards [meas.ae_eq_mk, ae_of_ae_map meas eq] with y hy h
  exact (congrArg (⇑(J f)) hy.symm).trans h

namespace ComplexCover.Potential
variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} (b : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  (i : κ) {U : Set (ι → ℂ)} (op : IsOpen U) (hd : IsCompact (closure U))
  (sub : closure U ⊆ (a.e i).source)

include op hd sub

theorem chart_map_le :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ (ν.restrict U).map (a.e i) ≤ c • b.probability ν := by
  obtain ⟨δ,hδ,lower⟩ := hd.exists_forall_le' ((b.continuous_density i).mono sub)
    (fun y hy => b.density_pos i y (sub hy))
  have inv := (inv_pos.mpr hδ).le
  refine ⟨ENNReal.ofReal δ⁻¹ * ENNReal.ofReal (b.referenceMass ν),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, ?_⟩
  rw [← smul_smul, ← inVolumeUnits, b.inVolumeUnits_probability]
  refine Measure.le_iff.mpr fun s hs => ?_
  have cmp := chartMeasure_dominates ν (a.e i) op.measurableSet (subset_closure.trans sub) inv
    (fun z hz => (inv_mul_cancel₀ hδ.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left (lower z (subset_closure hz)) inv)) hs
  rw [← b.volume_chart ν i] at cmp
  exact cmp.trans (mul_le_mul_right (Measure.restrict_apply_le _ _) _)

theorem chart_ae {f g : X → ℝ} (e : f =ᵐ[b.probability ν] g) :
    (f ∘ a.e i) =ᵐ[ν.restrict U] (g ∘ a.e i) := by
  obtain ⟨_,_,dom⟩ := b.chart_map_le ν i op hd sub
  have meas := ((a.e i).continuousOn.mono (subset_closure.trans sub)).aemeasurable
    (μ := ν) op.measurableSet
  exact ae_of_ae_map meas ((Measure.absolutelyContinuous_of_le_smul dom).ae_eq e)

theorem chartL2Pull :
    ∃ P : Lp ℝ 2 (b.probability ν) →L[ℝ] Lp ℝ 2 (ν.restrict U),
      ∀ f, P f =ᵐ[ν.restrict U] (⇑f ∘ a.e i) := by
  obtain ⟨_,hc,dom⟩ := b.chart_map_le ν i op hd sub
  exact exists_Lp_pull_of_map_le
    (((a.e i).continuousOn.mono (subset_closure.trans sub)).aemeasurable op.measurableSet)
    hc dom 2

end ComplexCover.Potential
end Kahler
