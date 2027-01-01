module

public import PCF.Equation.PressureEvolution
public import PCF.Equation.Charts.CoordinateShift

/-! # Constant shifts of strong scalar solutions

Subtracting a constant from the potential keeps the moving measure and
the pressure normalization fixed. The same pressure witness works at
every time, including the initial endpoint.
-/
@[expose] public section
namespace PCF.Flow.CoverChart
open Kahler MeasureTheory ComplexCoordinates

variable {H X κ E F : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ι : E →L[ℝ] F} (c : CoverChart H a ι)
  {u : E}

variable [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

theorem gauge_sub (hu : u ∈ c.domain) (k : ℝ) (p : E) :
    (c.gauge ν).value (u - k • c.unit,p) = (c.gauge ν).value (u,p) := by
  simp only [gauge, PCF.ParabolicTheory.Normalization.energy, Function.comp_apply, c.log_sub hu k]

theorem pressure_sub (x₀ : X) (sol : c.Solvable ν) (hu : u ∈ c.domain) (k : ℝ) :
    (c.poisson ν x₀ sol).pressure (u - k • c.unit) = (c.poisson ν x₀ sol).pressure u := by
  rw [c.pressure_eq_iff ν x₀ sol (c.sub_mem hu k), c.lap_sub hu, c.ricci_sub hu,
    c.gauge_sub ν hu, ← c.pressure_eq_iff ν x₀ sol hu]

variable {c ν}

theorem Evolves.shift {u : ℝ → E} {I : Set ℝ} (sol : c.Evolves ν u I) (k : ℝ) :
    c.Evolves ν (fun t => u t - k • c.unit) I := by
  refine ⟨sol.1.sub continuousOn_const, fun _ ht => c.sub_mem (sol.2.1 ht) k, ?_⟩
  intro t ht
  have hu := sol.2.1 ht
  obtain ⟨p,lap,gauge,d⟩ := sol.2.2 t ht
  refine ⟨p, ?_, ?_, ?_⟩
  · rwa [c.lap_sub hu, c.ricci_sub hu]
  · rwa [c.gauge_sub ν hu]
  · rw [c.log_sub hu]
    simpa only [map_sub] using d.sub_const (ι (k • c.unit))

end PCF.Flow.CoverChart
