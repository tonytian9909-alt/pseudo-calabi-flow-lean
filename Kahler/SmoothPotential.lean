module

public import Kahler.CoverProbability

/-! # Smooth scalar functions and smooth local Kähler potentials -/
@[expose] public section
namespace Kahler.ComplexCover
open scoped ContDiff

variable {ι κ X : Type*} [Fintype ι] [TopologicalSpace X]

def SmoothScalar (a : ComplexCover ι κ X) (φ : X → ℝ) : Prop :=
  ∀ i, ContDiffOn ℝ ∞ (φ ∘ a.e i) (a.e i).source

namespace Potential
variable [DecidableEq ι] {a : ComplexCover ι κ X} {b u : a.Potential}

def Smooth (b : a.Potential) : Prop :=
  ∀ i, ContDiffOn ℝ ∞ (b.v i) (a.e i).source

/-- Transfer smoothness through a global potential difference. -/
theorem Smooth.of_represents {φ : X → ℝ} (hb : b.Smooth) (h : b.Represents u φ) (hf : a.SmoothScalar φ) :
    u.Smooth := by
  intro i
  refine ((hf i).add (hb i)).congr fun y hy => ?_
  exact sub_eq_iff_eq_add.mp (h i y hy)

end Potential
end Kahler.ComplexCover
