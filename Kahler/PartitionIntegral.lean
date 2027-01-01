module

public import Kahler.CoverAtlas
import Kahler.WeakDirectionalTest
import Mathlib.Tactic.Ring

/-! # Localization of a measurable pairing

Each cutoff can be pulled back and extended by zero. A single open
subdomain with compact closure contains its support, independently of
the integrand and of both the metric and the volume convention.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open MeasureTheory Set
open scoped ENNReal

variable {ι κ M : Type*} [Fintype ι] [Fintype κ] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (w : a.Partition) (i : κ)

namespace Partition

def chartWeight : (ι → ℂ) → ℝ :=
  (a.e i).source.indicator (w.w i ∘ a.e i)

variable [CompactSpace M]

theorem chartWeight_support :
    HasCompactSupport (w.chartWeight i) ∧ tsupport (w.chartWeight i) ⊆ (a.e i).source :=
  Cutoff.in_coordinates (a.e i) (HasCompactSupport.of_compactSpace _) (w.support i)

theorem chartWeight_smooth : ContDiff ℝ 1 (w.chartWeight i) := by
  refine contDiff_of_tsupport_subset (a.e i).open_source ?_ (w.chartWeight_support i).2
  exact (w.cutoff i i).congr eqOn_indicator

theorem chartWeight_region :
    ∃ U, IsOpen U ∧ tsupport (w.chartWeight i) ⊆ U ∧
      closure U ⊆ (a.e i).source ∧ IsCompact (closure U) :=
  exists_open_between_and_isCompact_closure (w.chartWeight_support i).1.isCompact
    (a.e i).open_source (w.chartWeight_support i).2

end Partition

variable [DecidableEq ι] [MeasurableSpace M] [BorelSpace M]
  (b : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

/-- No smoothness or global pointwise bound on the two factors is required. -/
theorem Potential.integral_chartWeight {U : Set (ι → ℂ)}
    (inc : tsupport (w.chartWeight i) ⊆ U) (sub : U ⊆ (a.e i).source)
    {f g : M → ℝ} (hf : AEStronglyMeasurable f (b.volume ν))
    (hg : AEStronglyMeasurable g (b.volume ν)) :
    (∫ x, f x * w.w i x * g x ∂b.volume ν) = ∫ y in U,
      (f ∘ a.e i) y * w.chartWeight i y * (b.density i y * g (a.e i y)) ∂ν := by
  have hp := (a.e i).continuousOn.aemeasurable (μ := ν) (a.e i).open_source.measurableSet
  have hd := (b.continuous_density i).aemeasurable (μ := ν) (a.e i).open_source.measurableSet
  have meas : AEStronglyMeasurable (fun x => f x * w.w i x * g x)
      (chartMeasure ν (a.e i) (b.density i)) := by
    rw [← b.volume_chart]
    exact ((hf.mul (w.continuous i).aestronglyMeasurable).mul hg).restrict
  have outside (x) (hx : x ∉ (a.e i).target) : f x * w.w i x * g x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (mt (@w.support i x) hx), mul_zero,zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero outside,b.volume_chart]
  unfold chartMeasure at meas ⊢
  rw [integral_map (hp.mono_ac (withDensity_absolutelyContinuous _ _)) meas,
    integral_withDensity_eq_integral_toReal_smul₀ hd.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have zero (y) (hy : y ∉ U) :
      (f ∘ a.e i) y * w.chartWeight i y * (b.density i y * g (a.e i y)) = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (mt (@inc y) hy), mul_zero, zero_mul]
  have eq := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := ν.restrict (a.e i).source) zero
  rw [Measure.restrict_restrict_of_subset sub] at eq
  rw [eq]
  refine setIntegral_congr_fun (a.e i).open_source.measurableSet fun y hy => ?_
  rw [smul_eq_mul, ENNReal.toReal_ofReal (b.density_pos i y hy).le, Partition.chartWeight,
    indicator_of_mem hy]
  simp only [Function.comp_apply]
  ring

end Kahler.ComplexCover
