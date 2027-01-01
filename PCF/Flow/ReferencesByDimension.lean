module

public import PCF.Flow.BackgroundProblem

/-! # The actual literature inputs in each dimension

These equivalences work also for little Hölder initial data. They remove
the inactive branch and keep the same Sobolev exponent and atlas. The
admissibility of the orders is checked separately by the flow theorems.
-/
@[expose] public section
namespace PCF.Flow.GlobalReferences
open Kahler

variable {X κ : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X] [Fintype κ] {β q : ℝ}

/-- No weighted ∂̄ theory, including for stability and convergence,
is needed in complex dimension one. Both signed equations remain. -/
theorem curve_iff {a : ComplexCover (Fin 1) κ X} {b : a.Potential} {hb : b.Smooth} :
    GlobalReferences b hb β q ↔
      b.RiemannianHeat ∧ Schauder.Lunardi 2 β ∧ Schauder.Lunardi 2 (1 - 2 / q) ∧
      ∀ i, (ComplexCover.Form.metric (b.onBalls.ricciBackground hb.onBalls i)).YauEquation := by
  constructor
  · intro ref
    exact ⟨ref.curve rfl,ref.lunardi,by simpa using ref.curveSchauder rfl,ref.envelopes.penalty⟩
  rintro ⟨heat,lower,upper,penalty⟩
  exact ⟨fun h => (h rfl).elim, fun _ => heat, lower,
    by simp [ComplexCover.Potential.SobolevReference],
    fun _ => by simpa using upper, fun h => by omega,
    ⟨⟨penalty⟩,fun h => (h (Fintype.card_fin 1)).elim⟩⟩

/-- Only one Nash exponent and one whole-space estimate are needed.
The auxiliary equation is separate from the pair of signed equations. -/
theorem higher_iff {n : ℕ} {a : ComplexCover (Fin n) κ X} {b : a.Potential} {hb : b.Smooth}
    (hn : 2 ≤ n) :
    GlobalReferences b hb β q ↔
      LCMA.SpatialInputs a.ballRefinement ∧ Schauder.Lunardi (2*n) β ∧
      b.unitWedge.NashSobolevAt (2*n) (nashGain n) ∧ b.ChenHeReference q ∧
      (ComplexCover.Form.metric b.onBalls).YauEquation ∧
      ∀ i, (ComplexCover.Form.metric (b.onBalls.ricciBackground hb.onBalls i)).YauEquation := by
  have high : n ≠ 1 := by omega
  have dim : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  constructor
  · intro ref
    exact ⟨ref.spatial high,ref.lunardi,by simpa using ref.sobolev dim,ref.chenHe hn,
      ref.envelopes.auxiliary (by simpa using high),ref.envelopes.penalty⟩
  rintro ⟨spatial,lower,sob,ch,aux,penalty⟩
  exact ⟨fun _ => spatial,fun h => (high h).elim,lower,
    fun _ => by simpa using sob,fun h => (high h).elim,fun _ => ch,
    ⟨⟨penalty⟩,fun _ => aux⟩⟩

end PCF.Flow.GlobalReferences
