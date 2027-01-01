module

public import PCF.Stability.Projection.CompactOrbit
public import PCF.Stability.Projection.StationaryState
public import PCF.Properness.FormProperness
public import Kahler.PathDistance.CompactOrbitProjection

/-! # Compact orbit covers on the normalized slice

Apply the geometric estimates to the actual inverse pullbacks. Both
the covering radius and the output orbit are then read on scalar
potentials without retaining a coordinate representative.
-/
@[expose] public section
namespace PCF.Flow.NormalizedChart
open Kahler Kahler.ComplexCover MeasureTheory

variable {X κ : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}
  {b : a.Potential} (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
  (hd : b.BackgroundDistance) (hb : b.Smooth) (hn : 0 < n)
  {β : ℝ} (pos : 0 < β) (lt : β < 1)

theorem orbitSlice_eq_range (l : State b ν)
    (preserves : ∀ g : a.Aut₀, b.PreservesClass (fun x => g • x)) :
    letI := action ν (b.aut₀Action preserves) hd.connected
    (Form.metric b).orbitSlice l.val =
      Subtype.val '' Set.range (fun g : a.Aut₀ => g • l) := by
  let := hd.connected
  rw [orbitSlice_eq,metricOrbit_eq_range_pull ν preserves]
  rfl

theorem compactOrbitBalls (l : State b ν) (crit : ((family b ν).u l).ConstantScalar)
    (preserves : ∀ g : a.Aut₀, b.PreservesClass (fun x => g • x))
    (lo : Kahler.External.DarvasLower b ν) (rigid : Kahler.External.CscKUniquenessIn b)
    (inside : ∀ i, Metric.closedBall 0 2 ⊆ (a.e i).source) (atlas : a.UnitAtlas)
    (d : (chart b ν hd hb hn pos lt).ContinuationData ν) (e : d.cover.Estimates) :
    (Form.metric b).CompactOrbitBalls l.val := by
  let := pathMetric b ν
  let := action ν (b.aut₀Action preserves) hd.connected
  let high := d.analysis.higherData inside atlas
  let act := coverAction d.heat preserves lo
  have hl := high.isCscK (l := l) crit
  intro D
  obtain ⟨K,hK,mem,cover⟩ := high.compact_orbit e act hl (fun _ _ => rfl) rigid l D
  rw [orbitSlice_eq_range ν hd l preserves]
  refine ⟨K,hK,?_,?_⟩
  · intro v hv
    obtain ⟨g,hg⟩ := mem v hv
    exact ⟨_,⟨g,rfl⟩,hg⟩
  · rintro _ ⟨h,mh,rfl⟩ rad
    rw [b.distanceL1_eq_darvasDistance ν (darvasPoint b ν l) (darvasPoint b ν h)] at rad
    exact cover h mh rad

end PCF.Flow.NormalizedChart
