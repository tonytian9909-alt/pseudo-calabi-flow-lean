module

public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Differentiation of an integral on a compact space

The parameter can vary along a segment of metrics or a time interval.
Only values must extend continuously to the endpoints.
-/
@[expose] public section
noncomputable section
namespace Kahler.TimeIntegral
open MeasureTheory Set Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {I : Set ℝ} {t : ℝ}
  {u : ℝ → X → ℝ}

theorem slice (h : ContinuousOn (Function.uncurry u) (I ×ˢ univ)) (ht : t ∈ I) :
    Continuous (u t) :=
  h.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨ht, mem_univ _⟩

variable [MeasurableSpace X] [CompactSpace X] [OpensMeasurableSpace X]
  {ν : Measure X} [IsFiniteMeasure ν]

/-- Differentiation over a fixed compact space at an interior time. -/
theorem integral_deriv {g : ℝ → X → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (I ×ˢ univ))
    (hg : ContinuousOn (Function.uncurry g) (interior I ×ˢ univ))
    (hd : ∀ r ∈ interior I, ∀ x, HasDerivAt (fun j => u j x) (g r x) r)
    (ht : t ∈ interior I) :
    HasDerivAt (fun r => ∫ x, u r x ∂ν) (∫ x, g t x ∂ν) t := by
  obtain ⟨K, hK, hk, hi⟩ := exists_compact_subset isOpen_interior ht
  obtain ⟨B, hB⟩ := (hK.prod (isCompact_univ (X := X))).exists_bound_of_continuousOn
    (hg.mono (prod_mono hi Subset.rfl))
  have hm : ∀ᶠ r in 𝓝 t, AEStronglyMeasurable (u r) ν := by
    filter_upwards [mem_interior_iff_mem_nhds.mp ht] with r hr
    exact (slice hu hr).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (mem_interior_iff_mem_nhds.mp hk) hm
    ((slice hu (interior_subset ht)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (F' := g) (slice hg ht).aestronglyMeasurable
    (ae_of_all _ fun x r hr => hB (r,x) ⟨hr, mem_univ _⟩)
    (integrable_const (μ := ν) B)
    (ae_of_all _ fun x r hr => hd r (hi hr) x)).2

def speed (u : ℝ → X → ℝ) (r : ℝ) (x : X) := deriv (fun j => u j x) r

/-- A vanishing integral of the first variation implies equal endpoint
integrals. The derivative can be unbounded as the parameter approaches
either endpoint. -/
theorem integral_eq_of_speed {l r : ℝ} (hl : l < r)
    (hu : ContinuousOn (Function.uncurry u) (Icc l r ×ˢ univ))
    (hc : ContinuousOn (Function.uncurry (speed u)) (Ioo l r ×ˢ univ))
    (hd : ∀ t ∈ Ioo l r, ∀ x, DifferentiableAt ℝ (fun j => u j x) t)
    (hz : ∀ t ∈ Ioo l r, (∫ x, speed u t x ∂ν) = 0) :
    (∫ x, u l x ∂ν) = ∫ x, u r x ∂ν := by
  have hv : ContinuousOn (fun t => ∫ x, u t x ∂ν) (Icc l r) :=
    continuousOn_integral_of_compact_support (μ := ν) isCompact_univ hu
      (fun _ x _ hx => absurd (mem_univ x) hx)
  have df (t : ℝ) (ht : t ∈ Ioo l r) : HasDerivAt (fun s => ∫ x, u s x ∂ν) 0 t := by
    rw [← hz t ht]
    have he := integral_deriv (ν := ν) (t := t) (g := speed u) hu
    rw [interior_Icc] at he
    exact he hc (fun j hj x => (hd j hj x).hasDerivAt) ht
  obtain ⟨_, _, h⟩ := exists_hasDerivAt_eq_slope _ (fun _ => 0) hl hv df
  exact (sub_eq_zero.mp ((div_eq_zero_iff.mp h.symm).resolve_right (sub_ne_zero.mpr hl.ne'))).symm

end Kahler.TimeIntegral
