module

public import PCF.Flow.ConvergenceObservables
import PCF.Stability.Projection.StationaryState
import PCF.Stability.Projection.StationarySmoothing

/-! # Local control of spatial derivatives on the cscK locus

The constant trajectories use the same normalization and coordinate
space as the local evolution problem. Its positive-time smoothing
therefore controls the spatial jets of differences of critical points.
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
  {h₀ : H}

theorem critical_lipschitz (base : IsCscK c.model d.obs h₀) (k : ℕ) :
    ∃ ε B : ℝ, 0 < ε ∧ 0 < B ∧ ∀ h : H, IsCscK c.model d.obs h →
      ‖c.coord h - c.coord h₀‖ < ε →
        d.errors.potential k h h₀ ≤ B * ‖c.coord h - c.coord h₀‖ := by
  have zero (h : H) (crit : IsCscK c.model d.obs h) :
      (P.evolution ι log).velocity (c.coord h) = 0 := by
    apply c.sep
    intro x
    exact (r.data.realization.velocity h x).trans ((d.stationary h crit x).trans (map_zero _).symm)
  have tr (i : κ) (y : Fin n → ℂ) (hy : y ∈ Metric.closedBall 0 1) :
      (P.evolution ι log).Translates (fun z => c.ev (a.e i z)) y := by
    obtain ⟨R,e⟩ := r.geometry.translations i y (d.unitAtlas.inside i hy)
    exact ⟨R.pullback,e⟩
  obtain ⟨ε,B,hε,hB,cap⟩ := r.theory.stationary_lipschitz (c.adm h₀) (zero h₀ base)
    (fun i z => c.ev (a.e i z)) tr k
  refine ⟨ε,B,hε,hB,fun h crit near => ?_⟩
  have read (l : H) : (fun i y => c.ev (a.e i y) ((P.evolution ι log).ι (c.coord l))) =
      a.localScalar (c.family.φ l) := funext fun i => funext fun y => c.potential l _
  have bound := cap _ (c.adm h) (zero h crit) near
  rw [read h,read h₀] at bound
  exact bound

theorem critical_zero_lipschitz (base : IsCscK c.model d.obs h₀)
    (zero : c.family.φ h₀ = 0) (k : ℕ) :
    ∃ ε B : ℝ, 0 < ε ∧ 0 < B ∧ ∀ h : H, IsCscK c.model d.obs h →
      ‖c.coord h‖ < ε → chartSize c.family k h ≤ B * ‖c.coord h‖ := by
  have eq := c.toCoverChart.coord_eq_zero zero
  obtain ⟨ε,B,hε,hB,cap⟩ := d.critical_lipschitz base k
  refine ⟨ε,B,hε,hB,fun h crit near => ?_⟩
  have b := cap h crit (by rwa [eq,sub_zero])
  change Kahler.Spatial.ballNorm (a.localScalar (c.family.φ h - c.family.φ h₀)) k ≤ _ at b
  rw [eq,sub_zero,zero,sub_zero] at b
  exact b

end PCF.Flow.CoverModel.HigherData
