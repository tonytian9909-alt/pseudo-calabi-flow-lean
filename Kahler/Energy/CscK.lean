module

public import Kahler.CoverAutomorphism
public import Kahler.Energy.CoverMabuchiCocycle
public import Kahler.SmoothPotential

/-! # Constant scalar curvature and two static comparison theorems

The references concern smooth cohomologous metrics. The conclusions
involve no flow, dissipation, normalization of potentials or rate.
The pullback below has source u and target v, so v = g* u.
-/
@[expose] public section
namespace Kahler
open MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  {a : ComplexCover ι κ X}

def ComplexCover.Potential.ConstantScalar (u : a.Potential) : Prop :=
  ∃ c : ℝ, ∀ x, (u.frame u x).traceRicci = c

namespace External
variable (a : ComplexCover ι κ X) [CompactSpace X]

/-- Berman–Berndtsson, arXiv:1405.0401, Theorem 1.3. The group is
the identity component in the compact-open topology. -/
def CscKUniqueness : Prop :=
  ConnectedSpace X → ∀ (u v : a.Potential) (φ : X → ℝ),
    u.Smooth → v.Smooth → u.Represents v φ → a.SmoothScalar φ →
    u.ConstantScalar → v.ConstantScalar →
    ∃ g : a.Aut₀, u.MetricPull v (fun x => g • x)

variable [Fintype κ] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

/-- Chen–Tian, arXiv:math/0507148v1, Theorem 1.1.2. The relative
K-energy is measured from the cscK endpoint, in probability units. -/
def ChenTianMinimum : Prop :=
  ConnectedSpace X → ∀ (u v : a.Potential) (φ : X → ℝ),
    u.Smooth → u.ConstantScalar → u.Represents v φ → a.SmoothScalar φ →
    0 ≤ u.mabuchi ν v φ

end External
end Kahler
