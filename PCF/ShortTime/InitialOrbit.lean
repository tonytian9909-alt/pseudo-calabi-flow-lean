module

public import Kahler.SmoothOrbit
public import PCF.CkAlphaEstimate.CoverTransport

/-! # Smooth translated initial data in the strong chart

The coordinate change uses exactly the pointwise action in the atlas.
Only its orbit through the prescribed initial scalar requires smoothness.
-/
@[expose] public section
namespace PCF.Flow.CoverModel.Stable
open Kahler MeasureTheory
open scoped ContDiff

variable {H X κ E F Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure]
  {P : PCF.ParabolicTheory.Poisson E Y} {ι : E →L[ℝ] F} {log : E → F}
  (c : CoverModel H a ν (P.evolution ι log)) {i : κ} {y : Fin n → ℂ}
  (t : ChartTranslation (a.e i) y) [CompleteSpace E] [CompleteSpace F]

theorem smooth_initial (co : Coefficients c t) (one : ∀ x, c.ev x (ι P.one) = 1)
    (u₀ : E) (h : a.SmoothScalar (fun x => c.ev x (ι u₀))) :
    ContDiffAt ℝ ∞ (fun b => (change c t co one).act b u₀) 0 :=
  (c.coordinates.smooth_orbit c.distance.chartBiLip (σ := fun b => t.σ b)
    (v := fun b => act c t b u₀) t.continuous (ComplexCover.smoothAction_translation t)
    h (fun b => act_eval c t b u₀)).contDiffAt

end PCF.Flow.CoverModel.Stable
