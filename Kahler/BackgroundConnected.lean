module

public import Kahler.ChartDistance
public import Mathlib.Topology.Connected.PathConnected

/-! # Connectivity from the background distance

Each finite chart chain gives a path by concatenating its coordinate
segments. The real greatest lower bound in the definition of the
background distance ensures that such a chain exists for each pair.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι]

section
variable [TopologicalSpace X] {a : ComplexCover ι κ X} {b : a.Potential}

theorem joined_of_chain {x y : X} {r : ℝ} (p : Chain b.step x y r) : Joined x y := by
  induction p with
  | refl x => exact Joined.refl x
  | edge _ e =>
    obtain ⟨i,z,v,rfl,rfl,seg⟩ := e
    have line : Continuous (fun t : ℝ => z + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have c : ContinuousOn (fun t : ℝ => a.e i (z + t • v)) (Icc 0 1) :=
      (a.e i).continuousOn.comp line.continuousOn (fun t ht => (seg t ht).1)
    exact ⟨Path.ofLine c (by simp) (by simp)⟩
  | reverse _ ih => exact ih.symm
  | append _ _ ih jh => exact ih.trans jh

theorem pathConnected_of_linked [Nonempty X] (link : Chain.Linked b.step) :
    PathConnectedSpace X :=
  ⟨inferInstance, fun x y => (link x y).elim fun _ h => joined_of_chain h⟩

end

namespace BackgroundDistance
variable [MetricSpace X] [Nonempty X] {a : ComplexCover ι κ X} {b : a.Potential}

theorem pathConnected (base : b.BackgroundDistance) : PathConnectedSpace X :=
  pathConnected_of_linked (Chain.Linked.of_isGLB base)

theorem connected (base : b.BackgroundDistance) : ConnectedSpace X := by
  let := base.pathConnected
  infer_instance

end BackgroundDistance
end Kahler.ComplexCover.Potential
