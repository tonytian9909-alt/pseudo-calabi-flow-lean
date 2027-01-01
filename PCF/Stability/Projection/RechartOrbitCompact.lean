module

public import Kahler.PathDistance.CompactOrbitProjection
public import PCF.Properness.FormProperness

/-! # Compact covers of bounded orbits under a change of charts

The ambient d₁ distance is unchanged for every pair of scalar endpoints.
On the zero-energy slice the orbit itself is unchanged, so every compact
cover in the uniform topology works with exactly the same radius.
-/
@[expose] public section
open Kahler Kahler.ComplexCover MeasureTheory

variable {X κ J : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X] [Fintype κ] [Fintype J]

/-- Refinement preserves the entire set of path lengths used in the infimum. -/
theorem Kahler.ComplexCover.Rechart.distanceL1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ComplexCover ι κ X} (r : a.Rechart J) (b : a.Potential) (f g : X → ℝ) :
    (Form.metric (r.pull b)).distanceL1 f g = (Form.metric b).distanceL1 f g := by
  simp only [Form.distanceL1, Potential.lengthsL1_eq (MeasureTheory.volume : Measure (ι → ℂ)),
    r.darvasEdge_iff]

namespace PCF.Flow.NormalizedChart
variable {n : ℕ} {a : ComplexCover (Fin n) κ X} (r : a.Rechart J)
  {b : a.Potential} {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure]

/-- The functions representing the orbit are fixed, including their constants. -/
theorem rechart_orbitSlice (h : State b ν) :
    (Form.metric (r.pull b)).orbitSlice h.val = (Form.metric b).orbitSlice h.val := by
  change (Form.metric (r.pull b)).orbitSlice (rechartState ν r b h).val = _
  rw [orbitSlice_eq,orbitSlice_eq]
  ext f
  rw [Set.mem_image,Set.mem_image,(rechartState ν r b).surjective.exists]
  exact exists_congr fun k => and_congr_left' (rechart_mem_metricOrbit ν r h k)

/-- No change of the covering set or of the radius is necessary. -/
theorem rechart_compactOrbitBalls_state (h : State b ν) :
    (Form.metric (r.pull b)).CompactOrbitBalls h.val ↔ (Form.metric b).CompactOrbitBalls h.val := by
  simp only [Form.CompactOrbitBalls,rechart_orbitSlice r h,r.distanceL1]

theorem rechart_compactOrbitBalls (b : a.Potential) :
    (Form.metric (r.pull b)).CompactOrbitBalls 0 ↔ (Form.metric b).CompactOrbitBalls 0 :=
  rechart_compactOrbitBalls_state r (origin b volume)

end PCF.Flow.NormalizedChart
