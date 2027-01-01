module

public import PCF.Stability.Projection.CriticalSmoothing
public import PCF.Stability.Projection.StrongInterpolation

/-! # Linear spatial bounds on families of critical points

Chen–Zheng Lemma 7.4 and Remark 7.1. The smoothing estimate is only
used near the zero potential in the strong topology. A uniform higher
bound on the chosen family handles its complement. In particular, there
is no need to assume that small d₁ implies small strong norm.
-/
@[expose] public section
namespace PCF.Flow.CoverModel.HigherData
open Kahler MeasureTheory PCF.ParabolicTheory.Higher

variable {H X κ E F Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace E] [CompleteSpace F] [CompleteSpace Y]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure]
  {P : PCF.ParabolicTheory.Poisson E Y} {ι : E →L[ℝ] F} {log : E → F}
  {c : CoverModel H a ν (P.evolution ι log)} {r : c.Analysis} (d : HigherData r)
  {base : H} (crit : IsCscK c.model d.obs base) (zero : c.family.φ base = 0)
  (lo : Kahler.External.DarvasLower c.family.b ν)

include d crit zero lo

theorem critical_chartSize_le {U : Set H} (stat : ∀ h ∈ U, IsCscK c.model d.obs h)
    (geo : UniformGeometry d.obs U) (k : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ h ∈ U, chartSize c.family k h ≤
      A * c.family.b.darvasDistance ν 0 (c.family.φ h) := by
  let m := max 3 k
  have order : 3 ≤ m := le_max_left _ _
  obtain ⟨ε,B,he,hb,lip⟩ := d.critical_zero_lipschitz crit zero (2*m)
  have near : ∃ ε B : ℝ, 0 < ε ∧ 0 < B ∧ ∀ h ∈ U, ‖c.coord h‖ < ε →
      chartSize c.family (2*m) h ≤ B * ‖c.coord h‖ :=
    ⟨ε,B,he,hb,fun h hh => lip h (stat h hh)⟩
  obtain ⟨A,ha,est⟩ := c.toCoverChart.chartSize_le_darvasDistance d.unitAtlas
    c.smoothGeometry.smooth order (geo.1 (2*m)) near lo
  have hk : k ≤ 2*m := (le_max_right 3 k).trans (by omega)
  exact ⟨A,ha,fun h hh => ((d.unitAtlas.scalar (c.smoothGeometry.smooth h)).mono hk).trans
    (est h hh)⟩

end PCF.Flow.CoverModel.HigherData
