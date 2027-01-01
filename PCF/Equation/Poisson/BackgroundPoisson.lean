module

public import Kahler.BackgroundPoisson
public import PCF.Equation.Poisson.StaticPoisson
import PCF.ShortTime.HeatOrbit

/-! # Classical Poisson solvability at the chart origin

The zero-mean condition is taken in the actual probability volume.
Only the range of the frozen operator at zero is used.
-/
@[expose] public section
namespace PCF.Flow.CoverChart
open Kahler MeasureTheory

variable {H X κ E F : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ι : E →L[ℝ] F} (c : CoverChart H a ι)
  [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

theorem background_poisson (heat : c.FrozenHeat) : c.family.b.ClassicalPoisson ν := by
  intro f hf mean
  obtain ⟨_,lip⟩ := ComplexCover.lipschitz_of_chartBiLip c.distance.chartBiLip f hf
  obtain ⟨y,hy⟩ := c.lower.represents lip
  have p : c.family.b.Represents c.family.b (c.scalar (ι 0)) := by
    rw [map_zero,map_zero]
    exact c.family.b.represents_self
  have m : c.integralAt ν 0 (c.scalar y) = 0 := by
    rw [c.integral_represents ν c.zero_domain p]
    exact (integral_congr_ae (ae_of_all _ hy)).trans mean
  obtain ⟨v,hv⟩ := c.solvable_of_heat ν heat 0 c.zero_domain y m
  refine ⟨c.scalar (ι v),c.coordinates.regular v,fun x => ?_⟩
  rw [← c.lap_zero_apply,hv]
  exact hy x

end PCF.Flow.CoverChart
