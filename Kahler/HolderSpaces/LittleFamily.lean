module

public import Kahler.HolderSpaces.LittleAlgebra
public import Kahler.HolderSpaces.LittleGap

/-! # Local little Hölder estimates with a continuous parameter

The quotient is tested at the diagonal only. Continuity away from
the diagonal follows from the ordinary continuity of the values.
-/
@[expose] public section
noncomputable section
namespace Kahler.Little
open Set Filter
open scoped Topology NNReal

variable {A X Y E F G : Type*} [TopologicalSpace A] [MetricSpace X] [MetricSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {β : ℝ} {b : A} {x : X}

structure FamilyAt (β : ℝ) (f : A → X → E) (b : A) (x : X) : Prop where
  value : ContinuousAt (fun p : A × X => f p.1 p.2) (b,x)
  inc : ContinuousAt (fun p : A × X × X => quotient β (f p.1) p.2) (b,x,x)

namespace FamilyAt
variable {f g : A → X → E}
end FamilyAt
end Kahler.Little
