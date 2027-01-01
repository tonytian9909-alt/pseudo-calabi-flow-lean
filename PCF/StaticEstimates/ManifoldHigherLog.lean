module

public import PCF.StaticEstimates.StaticLCMA
public import LCMA.HigherLog
public import LCMA.DomainAverage
public import Kahler.DomainMaximal
import Kahler.BackgroundConnected

/-! # Higher-dimensional logarithmic continuity on the input manifold

The capacity argument for (5.22) uses only local literature inputs.
The proof uses the same smooth projection and the same background
probability for the weak solution and for every dyadic shift.
-/
@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory NormalizedChart
open scoped Manifold ContDiff

universe u v

/-- Fix the projected solve once on the background atlas. In particular
the projection estimates require no volume averages or weak-solution bounds. -/
private theorem LCMAReferences.with_higher_inputs {X : Type u} {κ : Type v}
    [MetricSpace X] [CompactSpace X] [Nonempty X] [Fintype κ]
    [MeasurableSpace X] [BorelSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}
    {b : a.Potential} (ref : LCMAReferences b) (hn : 2 ≤ n)
    (hd : b.BackgroundDistance) (hb : b.Smooth) {goal : Prop}
    (use : UniformMovingPoincare (b.energyFamily a.cutoffs volume) →
      LCMA.PotentialOscillation b → LCMA.SpatialInputs a → b.AffineMA →
      ∀ {E : Type (max u v)} {Y : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [CompleteSpace E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y],
      (∀ i : LCMA.SmoothClass b, LCMA.SlicePoisson i.val E Y) → goal) : goal := by
  let := hd.connected
  have dim : 0 < n := by omega
  have high : n ≠ 1 := by omega
  have pos : (0:ℝ) < 1/2 := by norm_num
  have lt : (1:ℝ)/2 < 1 := by norm_num
  let c := chart b volume hd hb dim pos lt
  let := c.completeStrong
  let := c.completeWeak
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have sm := smoothGeometry volume b hd hb dim pos lt
  have sol := ref.chart_solvable volume hd hb dim pos lt
  obtain ⟨pi,sob⟩ := ref.sobolev.full a.cutoffs volume hd hb (Fintype.card_fin n) dim
  have aux := (ref.auxiliary high).affine (by simpa using dim) hb
  exact use pi
    (fun _ hB => ContinuationEstimates.Static.uniform_cover_potential a.cutoffs volume pi sob hB)
    (ref.spatial high) aux (fun i => c.smoothProjection volume x sm sol i.val i.property)

/-- Both estimates of (5.28) and the local comparison data of Lemma 5.13.
The same chart works at every small scale for each center. -/
theorem manifold_lcma_projection_steps {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] {m : ℕ}
    [ChartedSpace (Fin (m+1) → ℂ) X] [IsManifold 𝓘(ℂ, Fin (m+1) → ℂ) ∞ X]
    {g : HermitianField (Fin (m+1)) X} (K : g.IsKahler) (hn : 2 ≤ m+1) :
    let h := K.toForm.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    LCMAReferences b → ∀ B : ℝ, 0 ≤ B → LCMA.ProjectionSteps b
      (LCMA.SmoothClass.family b volume) (fun i : LCMA.SmoothClass b => i.val) B
      (LCMA.rescaled (fun i : LCMA.SmoothClass b => i.val)) := by
  intro h b
  let := b.chartMetric
  intro ref B hB
  have hd := b.chartMetric_background
  apply ref.with_higher_inputs hn hd h.smooth
  intro pi osc spatial aux E Y _ _ _ _ _ _ poisson
  obtain ⟨ctl,fixed⟩ := LCMA.SmoothClass.control_with_barriers hn hd h.smooth pi osc spatial
    aux poisson B hB
  exact LCMA.projection_steps hn fixed ctl.comparison ctl.interior ctl.growth
    (fun _ => rfl) (fun i => i.property)

/-- Nested projected domains with the same ratio, initial scale,
inner polydisc constants and relative capacity bound at every pole. -/
theorem manifold_lcma_projected_nesting {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] {m : ℕ}
    [ChartedSpace (Fin (m+1) → ℂ) X] [IsManifold 𝓘(ℂ, Fin (m+1) → ℂ) ∞ X]
    {g : HermitianField (Fin (m+1)) X} (K : g.IsKahler) (hn : 2 ≤ m+1) :
    let h := K.toForm.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    LCMAReferences b → InverseCapacity.RelativeReferences m → ∀ B : ℝ, 0 ≤ B →
      LCMA.ProjectedNesting b (LCMA.SmoothClass.family b volume)
        (fun i : LCMA.SmoothClass b => i.val) B := by
  intro h b
  let := b.chartMetric
  intro ref rel B hB
  have hd := b.chartMetric_background
  have steps := manifold_lcma_projection_steps K hn ref B hB
  apply ref.with_higher_inputs hn hd h.smooth
  intro pi osc spatial aux E Y _ _ _ _ _ _ poisson
  have ctl := (LCMA.SmoothClass.control_with_barriers hn hd h.smooth pi osc spatial
    aux poisson B hB).1
  exact steps.nesting (by omega) hd rel ctl (fun i => .of_smooth h.smooth aux i.property)

/-- Tian–Zheng (1.11b) for n ≥ 2 conditional on their Lemma 5.13.
No weighted heat kernel, spectral basis or estimate on the shifted
bands is a parameter of this theorem. -/
theorem manifold_lcma_log_of_volume {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] {n : ℕ}
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ X]
    {g : HermitianField (Fin n) X} (K : g.IsKahler) (hn : 2 ≤ n) :
    let h := K.toForm.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    LCMAReferences b → LCMA.AveragedUnitVolumes b volume → LCMA.UniformHigherLog b volume := by
  intro h b
  let := b.chartMetric
  intro ref avg
  have hd := b.chartMetric_background
  apply ref.with_higher_inputs hn hd h.smooth
  intro pi osc spatial aux E Y _ _ _ _ _ _ poisson
  exact (manifold_lcma K (by omega) ref).higher_log hn hd h.smooth pi osc spatial aux poisson avg

/-- The geometric volume average (5.22) on the given manifold. No source
or weak solution is needed for this step. -/
theorem manifold_lcma_volume_average {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] {m : ℕ}
    [ChartedSpace (Fin (m+1) → ℂ) X] [IsManifold 𝓘(ℂ, Fin (m+1) → ℂ) ∞ X]
    {g : HermitianField (Fin (m+1)) X} (K : g.IsKahler) (hn : 2 ≤ m+1) :
    let h := K.toForm.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    LCMAReferences b → InverseCapacity.LocalBedfordTaylor m →
      InverseCapacity.RelativeReferences m → LCMA.AmbientGap m →
      InverseCapacity.DomainMaximality m → InverseCapacity.WeightedBedfordTaylor m →
      LCMA.AveragedUnitVolumes b volume := by
  intro h b
  let := b.chartMetric
  intro ref bt rel gap maximal weighted
  exact LCMA.volumeAverage_of_nesting (by omega) bt rel gap maximal.toLocal weighted
    (manifold_lcma_projected_nesting K hn ref rel)

/-- Tian–Zheng (1.11b) in complex dimension at least two. The volume
average, both energy comparisons and the two obstacle mass bounds
are derived for the original manifold from the local references. -/
theorem manifold_lcma_higher_log {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] {m : ℕ}
    [ChartedSpace (Fin (m+1) → ℂ) X] [IsManifold 𝓘(ℂ, Fin (m+1) → ℂ) ∞ X]
    {g : HermitianField (Fin (m+1)) X} (K : g.IsKahler) (hn : 2 ≤ m+1) :
    let h := K.toForm.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    LCMAReferences b → InverseCapacity.LocalBedfordTaylor m →
      InverseCapacity.RelativeReferences m → LCMA.AmbientGap m →
      InverseCapacity.DomainMaximality m → InverseCapacity.WeightedBedfordTaylor m →
      LCMA.UniformHigherLog b volume := by
  intro h b
  let := b.chartMetric
  intro ref bt rel gap maximal weighted
  exact manifold_lcma_log_of_volume K hn ref
    (manifold_lcma_volume_average K hn ref bt rel gap maximal weighted)

end PCF.Flow
