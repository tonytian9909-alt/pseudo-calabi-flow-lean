module

public import Kahler.RiemannianVolume
import Kahler.CompletedLp
import Mathlib.Tactic.Positivity

/-! # Completed volume in coordinates

Grigor'yan, Analysis on Manifolds, §1.6, Theorem 1.7. A chart with
a continuous positive density has exactly the coordinate Lebesgue null
sets. A countable cover then identifies the completed Borel σ-algebra
with the one given by measurability in each chart. No measurable
extension of a chart or density outside its open domain is required.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Measure Set Filter
open scoped ENNReal

/-- Completing the measure preserves a set integral even when the
domain is only measurable after completion and the integrand is only
a.e. measurable on that domain. -/
theorem setLIntegral_completion {V : Type*} [m : MeasurableSpace V] (ν : Measure V)
    {s : Set V} (hs : NullMeasurableSet s ν) {f : V → ℝ≥0∞} (hf : AEMeasurable f (ν.restrict s)) :
    (∫⁻ y : NullMeasurableSpace V ν in s, f y ∂ν.completion) = ∫⁻ y in s, f y ∂ν := by
  have le : m ≤ (inferInstance : MeasurableSpace (NullMeasurableSpace V ν)) :=
    fun _ h => h.nullMeasurableSet
  have trim : (ν.completion.trim le : Measure V) = ν := trim_completion ν
  have ind : AEMeasurable (s.indicator f) (ν.completion.trim le : Measure V) := by
    rw [trim]
    exact (aemeasurable_indicator_iff₀ hs).mpr hf
  have eq := lintegral_trim_ae (α := V) (μ := ν.completion) le ind
  have h := congrArg (fun μ : Measure V => ∫⁻ y, s.indicator f y ∂μ) trim
  exact (lintegral_indicator (μ := ν.completion) hs f).symm.trans
    (eq.symm.trans (h.trans (lintegral_indicator₀ hs f)))

section Chart
variable {V M : Type*} [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] (ν : Measure V)
  (e : OpenPartialHomeomorph V M) {ρ : V → ℝ}

/-- Restriction to the source is a measurable embedding, so the set
itself need not be Borel for this equality of outer measures. -/
theorem map_chart_apply (s : Set M) :
    (ν.restrict e.source).map e s = ν.restrict e.source (e ⁻¹' s) := by
  have hs := e.open_source.measurableSet
  have he : MeasurableEmbedding (e ∘ (Subtype.val : e.source → V)) :=
    (MeasurableEmbedding.subtypeVal e.open_target.measurableSet).comp
      e.toHomeomorphSourceTarget.measurableEmbedding
  have ha := e.continuousOn.aemeasurable (μ := ν) hs
  rw [← map_comap_subtypeVal hs] at ha ⊢
  rw [ha.map_map_of_aemeasurable measurable_subtypeVal.aemeasurable, he.map_apply,
    (MeasurableEmbedding.subtypeVal hs).map_apply]
  rfl

variable (hc : ContinuousOn ρ e.source) (hp : ∀ y ∈ e.source, 0 < ρ y)
include hc hp

/-- Almost-everywhere statements for an arbitrary predicate can be
checked before the positive weight and coordinate parametrization. -/
theorem ae_chartMeasure_iff {P : M → Prop} :
    (∀ᵐ x ∂chartMeasure ν e ρ, P x) ↔ ∀ᵐ y ∂ν.restrict e.source, P (e y) := by
  have hs := e.open_source.measurableSet
  have weight := (hc.aemeasurable (μ := ν) hs).ennreal_ofReal
  have nz : ∀ᵐ y ∂ν.restrict e.source, ENNReal.ofReal (ρ y) ≠ 0 :=
    (ae_restrict_mem hs).mono fun y hy => (ENNReal.ofReal_pos.mpr (hp y hy)).ne'
  rw [ae_iff, chartMeasure, ← restrict_withDensity hs, map_chart_apply,
    restrict_withDensity hs, ae_iff]
  exact ⟨fun h => withDensity_absolutelyContinuous' weight nz h,
    fun h => withDensity_absolutelyContinuous _ _ h⟩

theorem nullMeasurableSet_chartMeasure_iff {s : Set M} :
    NullMeasurableSet s (chartMeasure ν e ρ) ↔
      NullMeasurableSet (e.source ∩ e ⁻¹' s) ν := by
  have hs := e.open_source.measurableSet
  rw [inter_comm, ← nullMeasurableSet_restrict hs.nullMeasurableSet]
  constructor
  · rintro ⟨t,ht,h⟩
    refine ⟨_, chart_preimage_measurable e ht, ?_⟩
    have eq := (ae_chartMeasure_iff ν e hc hp (P := fun x => x ∈ s ↔ x ∈ t)).mp h
    filter_upwards [ae_restrict_mem hs, eq] with y hy he
    simpa only [mem_preimage, mem_inter_iff, hy, true_and] using he
  · rintro ⟨t,ht,h⟩
    refine ⟨_, chart_preimage_measurable e.symm ht, ?_⟩
    apply (ae_chartMeasure_iff ν e hc hp).mpr
    filter_upwards [ae_restrict_mem hs, h] with y hy he
    change e y ∈ s ↔ e y ∈ e.target ∩ e.symm ⁻¹' t
    simp only [mem_inter_iff, e.map_source hy, true_and, mem_preimage, e.left_inv hy]
    exact he

/-- Extend the open-chart density formula to the completion. -/
theorem chartMeasure_apply₀ {s : Set M} (hs : NullMeasurableSet s (chartMeasure ν e ρ)) :
    chartMeasure ν e ρ s = ∫⁻ y in e.source ∩ e ⁻¹' s, ENNReal.ofReal (ρ y) ∂ν := by
  have hm := (nullMeasurableSet_chartMeasure_iff ν e hc hp).mp hs
  have op := e.open_source.measurableSet
  rw [inter_comm, ← nullMeasurableSet_restrict op.nullMeasurableSet] at hm
  rw [chartMeasure, ← restrict_withDensity op, map_chart_apply, restrict_withDensity op,
    withDensity_apply₀ _ hm, restrict_restrict' op, inter_comm]

end Chart

namespace ComplexCover.Potential
variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (k : a.Potential)
local notation "λ₀" => (MeasureTheory.volume : Measure (ι → ℂ))

theorem continuousOn_realDensity (i : κ) : ContinuousOn (k.realDensity i) (a.e i).source :=
  (continuousOn_const.mul (k.continuous_density i)).congr fun _ hy => k.realDensity_eq hy

theorem realDensity_pos (i : κ) (y : ι → ℂ) (hy : y ∈ (a.e i).source) :
    0 < k.realDensity i y := by
  rw [k.realDensity_eq hy]
  exact mul_pos (by positivity) (k.density_pos i y hy)

variable [Countable κ] [MeasurableSpace M] [BorelSpace M]

theorem nullMeasurableSet_riemannianVolume_iff {s : Set M} :
    NullMeasurableSet s k.riemannianVolume ↔
      ∀ i, NullMeasurableSet ((a.e i).source ∩ a.e i ⁻¹' s) λ₀ := by
  have local_iff (i : κ) :
      NullMeasurableSet (s ∩ (a.e i).target) k.riemannianVolume ↔
        NullMeasurableSet ((a.e i).source ∩ a.e i ⁻¹' s) λ₀ := by
    rw [← nullMeasurableSet_restrict (a.e i).open_target.measurableSet.nullMeasurableSet,
      k.riemannianVolume_chart]
    exact nullMeasurableSet_chartMeasure_iff _ _ (k.continuousOn_realDensity i) (k.realDensity_pos i)
  refine ⟨fun h i => (local_iff i).mp
    (h.inter (a.e i).open_target.measurableSet.nullMeasurableSet), fun h => ?_⟩
  have cover : (⋃ i, s ∩ (a.e i).target) = s := by
    ext x
    exact mem_iUnion.trans ⟨fun ⟨_,hx,_⟩ => hx, fun hx => ⟨a.index x,hx,a.mem x⟩⟩
  exact cover ▸ NullMeasurableSet.iUnion (fun i => (local_iff i).mpr (h i))

theorem riemannianVolume_completion_chart (i : κ) {s : Set M}
    (hs : NullMeasurableSet s k.riemannianVolume) :
    k.riemannianVolume.completion (s ∩ (a.e i).target) =
      ∫⁻ y in (a.e i).source ∩ a.e i ⁻¹' s, ENNReal.ofReal (k.realDensity i y) ∂λ₀ := by
  refine (completion_apply k.riemannianVolume (s ∩ (a.e i).target)).trans ?_
  rw [← restrict_apply' (a.e i).open_target.measurableSet,
    k.riemannianVolume_chart]
  apply chartMeasure_apply₀ _ _ (k.continuousOn_realDensity i) (k.realDensity_pos i)
  rw [← k.riemannianVolume_chart]
  exact hs.mono restrict_le_self

/-- Grigor'yan (1.34) with both volume measures completed. -/
theorem riemannianVolume_completion_chart_completed (i : κ) {s : Set M}
    (hs : NullMeasurableSet s k.riemannianVolume) :
    k.riemannianVolume.completion (s ∩ (a.e i).target) =
      ∫⁻ y : NullMeasurableSpace (ι → ℂ) λ₀ in (a.e i).source ∩ a.e i ⁻¹' s,
        ENNReal.ofReal (k.realDensity i y) ∂λ₀.completion := by
  refine (k.riemannianVolume_completion_chart i hs).trans ?_
  have hn := k.nullMeasurableSet_riemannianVolume_iff.mp hs i
  have d := ((k.continuousOn_realDensity i).aemeasurable (μ := λ₀)
    (a.e i).open_source.measurableSet).ennreal_ofReal
  exact (setLIntegral_completion λ₀ hn (d.mono_measure
    (restrict_mono inter_subset_left le_rfl))).symm

end ComplexCover.Potential
end Kahler
