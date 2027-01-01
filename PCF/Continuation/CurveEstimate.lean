module

public import Kahler.CurvePotential
public import PCF.Equation.Poisson.BackgroundSchauder
public import PCF.ShortTime.ChartHeat
public import PCF.Equation.Charts.NormalizedChart

/-! # The static restart estimate on a Kähler curve

The scalar equation is Δφ = exp F − 1. Use Morrey directly on F and
apply a fixed-background Schauder bound at that exponent. The potential
already belongs to the little Hölder space by smoothness. No density
lower bound, third-derivative estimate or heat or Poisson solvability
on the manifold is used.
-/
@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory

variable {X κ : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}
  (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure] {q : ℝ}

namespace NormalizedChart

/-- Construct a second copy of the background spaces at the upper
exponent for this static estimate. The partition stays the same. -/
theorem curve_potentialEstimate {b : a.Potential} (hd : b.BackgroundDistance)
    (hb : b.Smooth) (one : n = 1) (hq : 2 * (n : ℝ) < q)
    (est : Schauder.WholeSpace (Fin n → ℂ) (1 - 2 * (n : ℝ) / q)) :
    b.PotentialEstimate ν q (1 - 2 * (n : ℝ) / q) hd.chartBiLip a.cutoffs := by
  have hn : 0 < n := by rw [one]; exact Nat.zero_lt_one
  have hq' := lt_trans (mul_pos zero_lt_two (Nat.cast_pos.mpr hn)) hq
  have pos := sub_pos.mpr ((div_lt_one hq').mpr hq)
  let c := chart b ν hd hb hn pos (ComplexCover.morrey_lt_one hn hq le_rfl)
  apply ComplexCover.Potential.PoissonSchauder.curve ν hd.chartBiLip one hq
  exact c.holderNorm_of_laplacian ν (c.frozen_apriori est 0 c.zero_domain)

end NormalizedChart
end PCF.Flow
