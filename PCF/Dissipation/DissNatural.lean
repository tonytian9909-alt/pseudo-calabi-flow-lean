module

public import PCF.Properness.CoverPull
public import PCF.Dissipation.SpeedNatural

/-! # Invariance of the velocity Dirichlet energy

Green's formula replaces the spatial gradient square by the product of
the normalized velocity and the scalar curvature defect. Both factors
pull back at a single state, including states in a compact closure.
-/
@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory

variable {H X κ : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ]

namespace Model.InCharts
variable {m : Model H X} {a : ComplexCover (Fin m.n) κ X} (d : m.InCharts a)
  (ν : Measure (Fin m.n → ℂ)) [haar : ν.IsAddHaarMeasure] {σ : X → X} {h k : H}

theorem diss_pull (mean : d.Mean ν) (center : ∀ s, m.moving s (m.P s) = 0)
    (hc : ConnectedSpace X)
    (hol : a.MapsHolomorphically σ) (bij : Function.Bijective σ)
    (metric : (d.u h).MetricPull (d.u k) σ) :
    d.diss ν k = d.diss ν h := by
  rw [diss, diss, ← (d.u k).pairing_self a.cutoffs ν (d.smoothSpeed k),
    ← (d.u h).pairing_self a.cutoffs ν (d.smoothSpeed h)]
  simp only [ComplexCover.Potential.pairing, d.lapSpeed_scalar, d.scalar_pull hol metric]
  rw [d.velocity_pull ν mean center hc hol bij metric]
  exact congrArg Neg.neg (metric.substitution ν hol bij
    (fun x => m.flowSpeed h x * (m.Rbar - d.scalar h x))
    ((a.continuous_test (d.smoothSpeed h)).mul (continuous_const.sub (d.contScalar h))))

end Model.InCharts

namespace CoverModel.Pullback
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [haar : ν.IsAddHaarMeasure]
  {A : PCF.ParabolicTheory.Operator E F} {G : Type*} [Group G] [MulAction G H]
  {c : CoverModel H a ν A} {base : H} (d : c.Pullback G base)

include d in
theorem diss_eq (g : G) (h : H) :
    c.charts.diss ν (haar := haar) (g • h) = c.charts.diss ν (haar := haar) h :=
  c.charts.diss_pull ν (haar := haar) c.mean c.centered c.distance.connected
    (d.hol g) (d.bij g) (d.moving g h)

end CoverModel.Pullback
end PCF.Flow
