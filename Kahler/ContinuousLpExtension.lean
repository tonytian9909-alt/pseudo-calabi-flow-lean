module

public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Topology.DenseEmbedding

/-! # Extending a contraction from a dense set of representatives

The graph consists of the pairs `(f,g)` satisfying the required identity.
The norm bound controls its second projection by the first, so the graph
extends without choosing representatives on a dense set.
-/
@[expose] public section
namespace Kahler
open MeasureTheory

/-- Lift an operator through a continuous linear map from a Banach space.
The bound at zero already gives uniqueness of representatives. -/
theorem contractive_lift {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (J : E →L[ℝ] H) (R : H →L[ℝ] H)
    (bound : ∀ f g, R (J f) = J g → ‖g‖ ≤ ‖f‖)
    (dense : Dense {f | ∃ g, R (J f) = J g}) :
    ∃ S : E →L[ℝ] E, ‖S‖ ≤ 1 ∧ ∀ f, R (J f) = J (S f) := by
  let G := LinearMap.ker ((R.comp J).toLinearMap.comp (LinearMap.fst ℝ E E) -
    J.toLinearMap.comp (LinearMap.snd ℝ E E))
  let D := (LinearMap.fst ℝ E E).comp G.subtype
  let A := (LinearMap.snd ℝ E E).comp G.subtype
  have eq (x : G) : R (J (D x)) = J (A x) := sub_eq_zero.mp x.property
  have hd : DenseRange D := by
    apply dense.mono
    rintro f ⟨g, h⟩
    exact ⟨⟨(f,g), sub_eq_zero.mpr h⟩, rfl⟩
  have cap (x : G) : ‖A x‖ ≤ 1 * ‖D x‖ := by
    rw [one_mul]
    exact bound _ _ (eq x)
  refine ⟨A.extendOfNorm D, LinearMap.opNorm_extendOfNorm_le hd zero_le_one cap, fun f => ?_⟩
  refine hd.induction_on (p := fun y => R (J y) = J (A.extendOfNorm D y)) f
    (isClosed_eq (R.continuous.comp J.continuous)
      (J.continuous.comp (A.extendOfNorm D).continuous)) fun x => ?_
  rw [LinearMap.extendOfNorm_eq hd ⟨1, cap⟩]
  exact eq x

/-- A dense set of continuous representatives and a uniform norm maximum
principle suffice to lift an L² operator to continuous functions. -/
theorem continuousLpExtension {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (R : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (bound : ∀ f g : C(X, ℝ), R (ContinuousMap.toLp 2 μ ℝ f) = ContinuousMap.toLp 2 μ ℝ g →
      ‖g‖ ≤ ‖f‖)
    (dense : Dense {f : C(X, ℝ) | ∃ g, R (ContinuousMap.toLp 2 μ ℝ f) =
      ContinuousMap.toLp 2 μ ℝ g}) :
    ∃ S : C(X, ℝ) →L[ℝ] C(X, ℝ), ‖S‖ ≤ 1 ∧
      ∀ f, R (ContinuousMap.toLp 2 μ ℝ f) = ContinuousMap.toLp 2 μ ℝ (S f) :=
  contractive_lift (ContinuousMap.toLp 2 μ ℝ) R bound dense

end Kahler
