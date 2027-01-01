module

public import PCF.ShortTime.FrozenRange
public import PCF.ShortTime.FrozenMaximum
public import Kahler.ChartSchauder

/-! # Frozen solvability from a single background heat flow

Only the background supplies classical heat trajectories. The estimate
on the other potentials uses the real whole-space theorem, with a fresh
constant for each fixed Laplacian.
-/
@[expose] public section
namespace PCF.Flow.CoverChart
open Kahler Parabolic Set

variable {H X κ E F : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ι : E →L[ℝ] F} (c : CoverChart H a ι)

theorem frozen_apriori (sch : Schauder.WholeSpace (Fin n → ℂ) c.lower.β)
    (u : E) (hu : u ∈ c.domain) : Apriori ι (c.lap u) := by
  let := c.completeStrong
  apply c.coordinates.apriori_of_schauder c.distance.chartBiLip c.scalar c.scalar_apply
    (c.lap u) c.family.b u hu _ _ sch
  · intro i z hz w
    have eq := c.lap_chart hu ⟨i,z,hz⟩ w
    rw [c.metric_split] at eq
    exact eq
  · intro v f sol B hb t ht
    have cap (s) (hs : s ∈ Icc (0 : ℝ) 1) : ‖c.scalar (f s)‖ ≤ ‖c.scalar‖ * B :=
      (c.scalar.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb s hs) (norm_nonneg _))
    exact (c.frozen_sup hu sol cap t ht).trans
      (mul_le_of_le_one_right ((norm_nonneg _).trans (cap t ht)) ht.2)

variable [MeasurableSpace X] [BorelSpace X] [Nonempty X]

theorem frozen_of_schauder (heat : c.family.b.HeatExistence)
    (sch : Schauder.WholeSpace (Fin n → ℂ) c.lower.β) : c.FrozenHeat :=
  c.frozen_of_estimate heat (c.frozen_apriori sch)

end PCF.Flow.CoverChart
