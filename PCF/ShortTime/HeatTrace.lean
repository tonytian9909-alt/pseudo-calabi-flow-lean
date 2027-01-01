module

public import PCF.ShortTime.HeatOrbit
public import Kahler.Heat.HeatTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Positive heat orbits with dense initial traces

Every strong initial value supplies a test for the two affine barriers.
Passing from real time to complex time cancels the factor two in the
Laplacian. The trace estimate is in the uniform norm on scalar functions.
-/
@[expose] public section
namespace PCF.Flow.CoverChart
open Kahler Set

variable {H X κ E F : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ι : E →L[ℝ] F} (c : CoverChart H a ι)
  [MeasurableSpace X] [BorelSpace X] [Nonempty X]

theorem heat_trace (h : c.family.b.HeatExistence) (z : E) :
    ∃ v : ℝ → E, ContinuousOn v (Ioi 0) ∧
      (∀ t, 0 < t → HasDerivAt (fun s => ι (v s)) (c.lap 0 (v t)) t) ∧
      ∀ t, 0 < t → ‖c.scalar (ι (v t - z))‖ ≤ ‖c.scalar (c.lap 0 z)‖ * t := by
  let f := c.scalar (ι z)
  let B := ‖c.scalar (c.lap 0 z)‖
  obtain ⟨u,_,hu,tr⟩ := h f
  obtain ⟨v,cv,eq,d⟩ := c.heat_orbit hu
  have reg : a.Twice f := c.coordinates.regular z
  have hp : 0 ≤ 2 * B := mul_nonneg zero_le_two (norm_nonneg _)
  have err (x : X) : |f x - f x| ≤ 0 := by simp
  have cap (x : X) : |2 * c.family.b.laplacian f x| ≤ 2 * B := by
    rw [abs_mul, abs_of_pos zero_lt_two, ← c.lap_zero_apply]
    exact mul_le_mul_of_nonneg_left ((c.scalar (c.lap 0 z)).norm_coe_le_norm x) zero_le_two
  refine ⟨v,cv,d,fun t ht => ?_⟩
  rw [map_sub, map_sub, eq t ht]
  refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) ht.le)).mpr fun x => ?_
  change |u (t/2) x - f x| ≤ B * t
  have bound (σ : ℝ) (hs : |σ| = 1) :=
    hu.barrier c.coordinates.pieces tr reg hs hp err cap (half_pos ht) x
  exact abs_le.mpr ⟨by linarith only [bound (-1) (by norm_num)], by linarith only [bound 1 abs_one]⟩

theorem dense_heat_traces (h : c.family.b.HeatExistence) :
    Dense {b : F | ∃ z : E, ι z = b ∧ ∃ v : ℝ → E, ContinuousOn v (Ioi 0) ∧
      (∀ t, 0 < t → HasDerivAt (fun s => ι (v s)) (c.lap 0 (v t)) t) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t, 0 < t → ‖c.scalar (ι (v t - z))‖ ≤ B * t} := by
  let := c.completeWeak
  apply (c.coordinates.denseRange c.distance.chartBiLip).mono
  rintro _ ⟨z,rfl⟩
  obtain ⟨v,cv,d,cap⟩ := c.heat_trace h z
  exact ⟨z,rfl,v,cv,d,_,norm_nonneg _,cap⟩

end PCF.Flow.CoverChart
