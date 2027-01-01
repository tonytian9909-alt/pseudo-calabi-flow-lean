module

public import PCF.Properness.IntrinsicProper
public import Kahler.PathDistance.D1Metric
import Kahler.NormalizedMetric

/-! # The ambient distance to the orbit of a normalized potential

Class preservation gives a lift of every inverse pullback. Connectedness
and equality of the two Aubin–Mabuchi energies make the lift unique.
The distance formula needs neither a moving Poincaré inequality nor a
comparison of the smooth path distance with an endpoint integral.
-/
@[expose] public section
namespace PCF.Flow.NormalizedChart
open Kahler MeasureTheory

variable {X κ : Type*} [MetricSpace X] [CompactSpace X] [ConnectedSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}
  {b : a.Potential} (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
  (preserves : ∀ g : a.Aut₀, b.PreservesClass (fun x => g • x))

/-- The normalized representatives of the inverse pullbacks in (6.6). -/
theorem metricOrbit_eq_range_pull (h : State b ν) :
    metricOrbit h = Set.range (fun g => pull ν (b.aut₀Action preserves) g h) := by
  ext k
  constructor
  · rintro ⟨g,p⟩
    have q := pull_metric ν (b.aut₀Action preserves) g h
    refine ⟨g, Subtype.ext ?_⟩
    exact ((family b ν).represents _).eq_of_metric_eq_of_aubinMabuchi_eq ν
      ((family b ν).represents k) (q.same_target p)
      ((normalized b ν _).trans (normalized b ν k).symm)
  · rintro ⟨g,rfl⟩
    exact ⟨g,pull_metric ν (b.aut₀Action preserves) g h⟩

/-- Tian–Zheng Definition 6.1. The endpoints are normalized, while
the paths in the infimum range over all smooth Kähler potentials. -/
theorem metricOrbitDist_eq_iInf_distanceL1 (h : State b ν) :
    metricOrbitDist h = ⨅ g : a.Aut₀,
      (ComplexCover.Form.metric b).distanceL1 0 (pull ν (b.aut₀Action preserves) g h).val := by
  rw [metricOrbitDist,metricOrbit_eq_range_pull ν preserves,← Set.range_comp']
  apply congrArg sInf
  apply congrArg Set.range
  funext g
  exact (b.distanceL1_eq_darvasDistance ν (darvasPoint b ν (origin b ν))
    (darvasPoint b ν (pull ν (b.aut₀Action preserves) g h))).symm

end PCF.Flow.NormalizedChart
