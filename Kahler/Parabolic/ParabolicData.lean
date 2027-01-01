module

public import Kahler.Parabolic.FrozenCauchy
public import Kahler.Heat.HeatCoordinates

/-! # Zero-initial-value data for the method of continuity

The estimate is tested only on existing solutions. Solvability on a
dense set of forcings is a separate condition at a single operator.
-/
@[expose] public section
namespace Kahler.Parabolic
open Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def Apriori (ι D : E →L[ℝ] F) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ u f, Solves ι D 1 0 f u → ∀ B : ℝ,
    (∀ t ∈ Icc 0 1, ‖f t‖ ≤ B) → ∀ t ∈ Icc 0 1, ‖u t‖ ≤ C * B

def DenseForcing (ι D : E →L[ℝ] F) : Prop :=
  Dense {f : TimePath 1 F | ∃ u, Solves ι D 1 0 (TimePath.read f) u}

end Kahler.Parabolic
