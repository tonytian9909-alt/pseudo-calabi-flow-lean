module

public import Kahler.ChainDistance
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.Compact

/-! # A compatible metric from a separating chain distance -/
@[expose] public section
namespace Kahler.Chain

/-- Every neighborhood of x contains a chain ball because the distance
from x has a positive lower bound on the compact complement. The resulting
metric keeps both the original topology and the specified distance by definition. -/
@[instance_reducible]
noncomputable def metricSpace {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {w : X → X → ℝ → Prop} (link : Linked w) (ct : ∀ x, Continuous (distance w x))
    (sep : ∀ x y, distance w x y = 0 → x = y) : MetricSpace X := by
  refine MetricSpace.ofDistTopology (distance w) (diag w) (symm w) (triangle link) ?_ sep
  intro s
  constructor
  · intro op x hx
    have pos : ∀ y ∈ sᶜ, 0 < distance w x y := fun y hy =>
      (distance_nonneg w x y).lt_of_ne fun e => hy (sep x y e.symm ▸ hx)
    obtain ⟨r, hr, lower⟩ := op.isClosed_compl.isCompact.exists_forall_le'
      (ct x).continuousOn pos
    exact ⟨r, hr, fun y hy => Classical.byContradiction fun off => hy.not_ge (lower y off)⟩
  · intro h
    refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
    obtain ⟨r, hr, sub⟩ := h x hx
    exact ⟨{y | distance w x y < r}, fun y hy => sub y hy,
      isOpen_lt (ct x) continuous_const, (diag w x).trans_lt hr⟩

end Kahler.Chain
