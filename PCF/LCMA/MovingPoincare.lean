module

public import Kahler.MovingPoincare
public import PCF.LCMA.Testing

/-!
# An alternative input to the energy bound in Claim 5.8

Tian–Zheng, arXiv:2612.44063v1, pp. 8–9 and 46. The paper proves
(2.2b) via the inverse operator. Here a moving-volume Poincaré input
gives the bound needed for (5.11) by a change of mean and measure.
No inverse-operator estimate, oscillation decay or resolvent existence
is included in the external Poincaré hypothesis.
-/

@[expose] public section
namespace PCF.LCMA
open MeasureTheory Kahler

variable {X H : Type*} [MetricSpace X] [MeasurableSpace X] {ν : Measure X}

/-- The weak equation (5.7) tested with v, separately from all spatial
inequalities. The mean and the source integral use the background ν.
The form a.energy is computed with moving volume exp(F) ν. -/
structure WeakTest (a : MovingSlice ν) (t : ℝ) (u v : X → ℝ) : Prop where
  admissible : a.Admissible v
  centered : (∫ x, v x ∂ν) = 0
  integrable : Integrable (fun x => v x * (u x - v x)) ν
  equation : a.energy v = t⁻¹ * ∫ x, v x * (u x - v x) ∂ν

variable [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure ν] {a : H → MovingSlice ν}

/-- Exactly the field Tested.poincare with a constant uniform in the
slice and the resolvent scale, and q identified by the weak test. -/
theorem moving_poincare_for_tested (h : UniformMovingPoincare a) (B : ℝ) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ i, (∀ x, |(a i).F x| ≤ B) →
      ∀ t u v, WeakTest (a i) t u v →
        ∃ q : ℝ, (∫ x, (v x)^2 ∂ν) ≤ P * q ∧
          q = t⁻¹ * ∫ x, v x * (u x - v x) ∂ν := by
  obtain ⟨P, hp, bound⟩ := h.background B
  exact ⟨P, hp, fun i hi _ _ v test =>
    ⟨(a i).energy v, bound i hi v test.admissible test.centered, test.equation⟩⟩

/-- Replace only the Poincaré constant. The oscillation recurrence and
comparison of balls are still required on the actual approximant. -/
theorem tested_of_moving (h : UniformMovingPoincare a) (B : ℝ) :
    ∃ P : ℝ, ∃ hp : 0 ≤ P, ∀ s : ScaleParameters, ∀ i, (∀ x, |(a i).F x| ≤ B) →
      ∀ (t : ℝ) (u v : X → ℝ), WeakTest (a i) t u v →
      (∀ M E : ℝ, (∀ x, |v x| ≤ M) → 0 ≤ E → (∀ x, |u x - v x| ≤ E) →
        ∃ O : ℝ → ℝ, OscillationRecurrence s.a s.θ s.C s.r₀ M (t⁻¹ * E) O ∧
          ∀ r : ℝ, 0 < r → r ≤ s.r₀ → ∀ x y, dist x y ≤ s.b * r ^ s.κ →
            |v x - v y| ≤ O r) →
      Tested ν { s with P := P, P_nn := hp } t u v := by
  obtain ⟨P, hp, bound⟩ := moving_poincare_for_tested h B
  exact ⟨P, hp, fun _ i hi t u v test osc =>
    ⟨test.admissible.2.1, test.integrable, bound i hi t u v test, osc⟩⟩

end PCF.LCMA
