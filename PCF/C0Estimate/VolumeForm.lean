module

public import PCF.C0Estimate.DensityMoments

/-! # The full finite-time volume estimate, Tian–Zheng Theorem 6.2

The short-time linear inputs supply the Poisson solver in the common
coordinates. The two penalty equations apply to the same fixed forms
as in the long-time argument. No quantitative continuation or smoothing
estimate is used.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow
open Kahler MeasureTheory Set NormalizedChart

variable {X κ : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}
  {b : a.Potential} {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure]
  {hd : b.BackgroundDistance} {hb : b.Smooth} {hn : 0 < n}
  {β : ℝ} {pos : 0 < β} {lt : β < 1}

namespace NormalizedChart

theorem momentEndpoints (heat : (chart b ν hd hb hn pos lt).FrozenHeat) :
    (momentModel b ν hd hb hn pos lt heat).charts.ThroughBoundary := by
  let c := chart b ν hd hb hn pos lt
  let x₀ := Classical.arbitrary X
  let sm := smoothGeometry ν b hd hb hn pos lt
  let := c.completeStrong
  let := c.completeWeak
  let th := c.cauchy ν x₀ heat
  let d := (c.canonicalGeometry ν x₀ sm heat (normalized b ν)).data th
  exact d.endpoints th

def densityEstimates (heat : (chart b ν hd hb hn pos lt).FrozenHeat)
    (refs : b.ContactReferences hb) {p : ℝ} (hp : 1 < p) :
    MomentEstimates (momentModel b ν hd hb hn pos lt heat).model p := by
  let model := momentModel b ν hd hb hn pos lt heat
  have static : model.ContactEstimates := model.contactEstimates_iff.mpr refs
  exact static.momentEstimates (normalized b ν) (momentEndpoints heat) hp

end NormalizedChart

namespace DensityMoments

theorem bounds_of_frozen
    (heat : (chart b.onBalls volume hd.onBalls hb.onBalls hn pos lt).FrozenHeat)
    (refs : b.onBalls.ContactReferences hb.onBalls) {p : ℝ} (hp : 1 < p) :
    Bounds b p := by
  let m := momentModel b.onBalls volume hd.onBalls hb.onBalls hn pos lt heat
  have mean (f : X → ℝ) : m.model.mean f = ∫ x, f x ∂b.probability volume := by
    rw [m.mean]
    change (∫ x, f x ∂(a.ballRechart.pull b).probability volume) = _
    rw [a.ballRechart.probability]
  refine Bounds.of_model (m := m.model) rfl mean (densityEstimates heat refs hp) ?_
  intro T U path level
  exact solution_onBalls (hd := hd) (hb := hb) heat path level (convex_Ico 0 T) (uniqueDiffOn_Ico 0 T)

/-- Theorem 6.2. The coefficient is independent of the exponent,
the initial data, the Haar unit, and the time horizon. -/
theorem volume_form (hd : b.BackgroundDistance) (hb : b.Smooth) (hn : 0 < n)
    (heat : b.HeatExistence) (sch : Schauder.Lunardi (2*n) (1/4))
    (refs : b.onBalls.ContactReferences hb.onBalls) :
    0 < coefficient b ∧ ∀ p : ℝ, 1 < p → Bounds b p := by
  have pos : (0:ℝ) < 1/4 := by norm_num
  have lt : (1:ℝ)/4 < 1 := by norm_num
  let c := chart b.onBalls volume hd.onBalls hb.onBalls hn pos lt
  have frozen := c.frozen_of_schauder heat.onBalls (sch.complex hn pos lt)
  exact ⟨coefficient_pos b,fun _ hp => bounds_of_frozen (hd := hd) (hb := hb) frozen refs hp⟩

end DensityMoments
end PCF.Flow
