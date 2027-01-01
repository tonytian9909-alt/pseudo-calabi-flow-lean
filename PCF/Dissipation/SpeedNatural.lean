module

public import PCF.Dissipation.CoverStationary
public import Kahler.CoverPoissonUnique
public import Kahler.CoverBiholomorph
public import Kahler.CoverSubstitution

/-! # Naturality of the normalized velocity

At a single time, the velocity is the unique solution of the Poisson
equation with source average scalar curvature minus scalar curvature,
and zero mean for the moving probability. This proof requires neither
a trajectory nor an equivariance hypothesis for the pressure.
-/
@[expose] public section
namespace PCF.Flow.Model.InCharts
open Kahler MeasureTheory

variable {H X κ : Type*} [MetricSpace X] {m : Model H X}
  {a : ComplexCover (Fin m.n) κ X} (d : m.InCharts a)
  {σ : X → X} {h k : H}

theorem scalar_intrinsic (h : H) (x : X) :
    d.scalar h x = ((d.u h).frame (d.u h) x).traceRicci := by
  rw [scalar, d.ricci, lapF, ← d.density, d.b.traceRicci_change (d.u h) (d.u h)]

theorem scalar_pull (hol : a.MapsHolomorphically σ)
    (metric : (d.u h).MetricPull (d.u k) σ) (x : X) :
    d.scalar k x = d.scalar h (σ x) := by
  rw [d.scalar_intrinsic, d.scalar_intrinsic, metric.traceRicci hol]

variable [Fintype κ] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  (ν : Measure (Fin m.n → ℂ)) [haar : ν.IsAddHaarMeasure]

theorem velocity_pull (mean : d.Mean ν) (center : ∀ s, m.moving s (m.P s) = 0)
    (hc : ConnectedSpace X)
    (hol : a.MapsHolomorphically σ) (bij : Function.Bijective σ)
    (metric : (d.u h).MetricPull (d.u k) σ) :
    m.flowSpeed k = m.flowSpeed h ∘ σ := by
  let := hc
  have hf := d.smoothSpeed h
  apply (d.u k).poisson_unique (μ := (d.u k).probability ν) (d.smoothSpeed k) (hol.twice hf)
  · exact (d.speed_zero ν mean center k).trans
      ((metric.substitution ν hol bij _ (a.continuous_test hf)).trans
        (d.speed_zero ν mean center h)).symm
  · intro x
    rw [metric.laplacian hol hf, d.lapSpeed_scalar, d.lapSpeed_scalar, d.scalar_pull hol metric]

end PCF.Flow.Model.InCharts
