module

public import Kahler.BoundedPSH
public import Kahler.EnergyComparisonLimits

/-! # Ordered comparisons for bounded plurisubharmonic functions

The first version compares two functions above a common barrier.
The second requires equality near the boundary instead. Neither
notion involves extremal functions or a choice of obstacles.
-/
@[expose] public section
namespace Kahler.InverseCapacity
open Set MeasureTheory

variable {m : ℕ}

/-- Claim 5.17 on a fixed domain with a specified lower barrier. -/
def EnergyComparisonOn (D : Set (Fin m → ℂ)) (MA : (D → ℝ) → Measure D)
    (ρ : D → ℝ) : Prop :=
  ∀ u v : D → ℝ, boundedPSH D u → boundedPSH D v →
    ∀ L : ℝ, 0 < L → L • ρ ≤ u → u ≤ v → (∀ x, v x ≤ 0) → Comparison MA m u v

/-- Only pairs equal outside a compact interior set are needed in the
smoothing step. Finiteness on the whole domain is required for pairing. -/
def CompactEnergyComparison (D : Set (Fin m → ℂ)) (MA : (D → ℝ) → Measure D) : Prop :=
  ∀ f g, boundedPSH D f → boundedPSH D g → f ≤ g →
    IsFiniteMeasure (MA f) → IsFiniteMeasure (MA g) →
    ∀ K : Set D, IsCompact K → (∀ x, x ∉ K → f x = g x) → Comparison MA m f g

end Kahler.InverseCapacity
