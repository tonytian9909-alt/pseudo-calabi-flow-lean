module

public import PCF.StaticEstimates.StaticLCMA
public import LCMA.SuperEstimates
public import LCMA.SmoothElliptic
import Mathlib.Tactic.NormNum

/-! # Linearized super-potentials on a compact Kähler manifold

Reuse the static projected solver of the weak estimates. Only the
regularity of a fixed elliptic equation with smooth coefficients is
added to the references for the uniform estimates.
-/
@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory NormalizedChart

theorem LCMAReferences.superPotential {X κ : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [Fintype κ] [MeasurableSpace X] [BorelSpace X] {n : ℕ}
    {a : ComplexCover (Fin n) κ X} {b : a.Potential}
    (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure] (ref : LCMAReferences b)
    (hd : b.BackgroundDistance) (hb : b.Smooth) (hn : 0 < n)
    (interior : Schauder.GilbargTrudingerSmooth (2*n)) :
    LCMA.UniformSuperEstimates a.cutoffs ν hb := by
  let := hd.connected
  have pos : (0:ℝ) < 1/2 := by norm_num
  have lt : (1:ℝ)/2 < 1 := by norm_num
  let c := chart b ν hd hb hn pos lt
  let := c.completeStrong
  let := c.completeWeak
  obtain ⟨x⟩ := ‹Nonempty X›
  have sm := smoothGeometry ν b hd hb hn pos lt
  have sol := ref.chart_solvable ν hd hb hn pos lt
  exact (ref.regularity ν hd hb hn).superPotential hb
    (fun g => LCMA.SmoothElliptic.of_gilbargTrudinger g (by simpa using interior))
    (fun g hg => c.smoothProjection ν x sm sol g hg)

open scoped Manifold ContDiff

theorem manifold_lcma_superpotential {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]
    {n : ℕ} [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ X]
    {g : HermitianField (Fin n) X} (K : g.IsKahler) (hn : 0 < n) :
    let h := K.toForm.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    LCMAReferences b → Schauder.GilbargTrudingerSmooth (2*n) →
      LCMA.UniformSuperEstimates h.atlas.cutoffs volume h.smooth := by
  intro h b
  let := b.chartMetric
  intro ref interior
  exact ref.superPotential volume b.chartMetric_background h.smooth hn interior

end PCF.Flow
