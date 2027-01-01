module

public import Kahler.CoverEnergy
public import PCF.W1pEstimate.Static.CoverOscillation

/-! # Oscillation of a potential from the log-density bound

The background and moving probability measures use a common normalization.
The only differential identities tested here are the Laplacian of the
potential difference in the two metrics.
-/
@[expose] public section
namespace PCF.ContinuationEstimates.Static
open Kahler MeasureTheory

variable {n : ℕ} {κ M : Type*} [MetricSpace M] {a : ComplexCover (Fin n) κ M}
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M] [Fintype κ]
  {b u : a.Potential} (w : a.Partition) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

theorem PotentialTests.energy {φ : M → ℝ} (h : b.Represents u φ) :
    PotentialTests (b.energyFamily w ν b.origin) (b.energyFamily w ν h.member) n φ
      (fun x => Wedge.trace (b.frame u x).a) (fun x => Wedge.trace (b.frame u x).w) := by
  obtain ⟨ω, _, A, B, mov, bas, _, φ₀, φ₁⟩ := OscillationTests.cover_charts
    (base := b.energyFamily w ν b.origin) (moving := b.energyFamily w ν h.member)
    h w ν rfl (b.origin_volume w ν) rfl (b.length_reference u) (b.length_moving u)
    (fun _ _ d => ⟨d, d⟩)
  simpa only [Fintype.card_fin] using φ₁.potential_tests bas mov φ₀

/-- Choose the constant before selecting either the metric or its
representative. Adding a spatial constant to φ preserves the estimate. -/
theorem uniform_cover_potential
    (hp : UniformMovingPoincare (b.energyFamily w ν))
    (hs : UniformMovingSobolev n (b.energyFamily w ν)) {B : ℝ} (hB : 0 ≤ B) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ u : a.Potential, (∀ x, |b.ratio u x| ≤ B) →
      ∀ φ : M → ℝ, b.Represents u φ → ∀ x y, |φ x - φ y| ≤ A := by
  obtain ⟨A, ha, test⟩ := uniform_potential_oscillation hp hs b.origin
    (b.origin_volume w ν) (b.origin_log w ν) hB
  exact ⟨A, ha, fun _ hf φ h => test h.member hf φ _ _ (.energy w ν h)⟩

end PCF.ContinuationEstimates.Static
