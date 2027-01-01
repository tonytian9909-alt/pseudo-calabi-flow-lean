module

public import Kahler.Pluripotential.PlurisubharmonicMax
public import Mathlib.Topology.Connected.LocallyConnected

/-! # Relatively compact components of strict sublevels

Restricting to the component of a prescribed connected set preserves the
level on the boundary. Subtracting that level gives a negative exhaustion
when the defining function is plurisubharmonic.
-/
@[expose] public section
namespace Kahler
open Set

section Topology
variable {E : Type*} [TopologicalSpace E] {O K A V : Set E} {f : E → ℝ} {a : ℝ}

/-- A connected domain surrounding `A`, with closure in the prescribed
compact container `K` and boundary at the chosen level. -/
structure SublevelComponent (O K A : Set E) (f : E → ℝ) (a : ℝ) (V : Set E) : Prop where
  isOpen : IsOpen V
  isConnected : IsConnected V
  contains : A ⊆ V
  sublevel : V ⊆ {x | x ∈ O ∧ f x < a}
  compact : IsCompact (closure V)
  closure_subset : closure V ⊆ K
  inside : closure V ⊆ O
  le : ∀ x ∈ closure V, f x ≤ a
  frontier_eq : ∀ x ∈ frontier V, f x = a

/-- Relative closedness of a connected component needs no separation
or local connectedness assumptions. -/
theorem closure_component_inter_subset (S : Set E) (x₀ : E) :
    closure (connectedComponentIn S x₀) ∩ S ⊆ connectedComponentIn S x₀ := by
  by_cases h : x₀ ∈ S
  · have sub := subset_inter (subset_closure (s := connectedComponentIn S x₀))
      (connectedComponentIn_subset S x₀)
    exact (isPreconnected_connectedComponentIn.subset_closure sub inter_subset_left)
      |>.subset_connectedComponentIn (sub (mem_connectedComponentIn h)) inter_subset_right
  · simp [connectedComponentIn_eq_empty h]

/-- The entire strict sublevel is trapped in `K`, but it can have several
components. Only the component containing `A` is retained. -/
theorem sublevel_component [T2Space E] [LocallyConnectedSpace E] {x₀ : E}
    (op : IsOpen O) (cf : ContinuousOn f O) (ck : IsCompact K) (ko : K ⊆ O)
    (sk : {x | x ∈ O ∧ f x < a} ⊆ K) (ca : IsPreconnected A) (hx : x₀ ∈ A)
    (asub : A ⊆ {x | x ∈ O ∧ f x < a}) :
    SublevelComponent O K A f a (connectedComponentIn {x | x ∈ O ∧ f x < a} x₀) := by
  let S := {x | x ∈ O ∧ f x < a}
  let D := connectedComponentIn S x₀
  have os : IsOpen S := cf.isOpen_inter_preimage op isOpen_Iio
  have od : IsOpen D := os.connectedComponentIn
  have sub : D ⊆ S := connectedComponentIn_subset S x₀
  have trapped : closure D ⊆ K := closure_minimal (sub.trans sk) ck.isClosed
  have inside := trapped.trans ko
  have bound : MapsTo f D (Iio a) := fun _ hy => (sub hy).2
  have le : MapsTo f (closure D) (Iic a) := by
    rw [← closure_Iio]
    exact bound.closure_of_continuousOn (cf.mono inside)
  refine ⟨od, isConnected_connectedComponentIn_iff.mpr (asub hx),
    ca.subset_connectedComponentIn hx asub, sub,
    ck.of_isClosed_subset isClosed_closure trapped, trapped, inside, fun _ hy => le hy, ?_⟩
  rw [od.frontier_eq]
  intro x hx
  exact (show f x ≤ a from le hx.1).antisymm (le_of_not_gt fun low =>
    hx.2 (closure_component_inter_subset S x₀ ⟨hx.1, inside hx.1, low⟩))

/-- At any lower threshold the boundary is excluded, so cutting down
the open component is the same as cutting down its compact closure. -/
theorem SublevelComponent.compact_sublevel (d : SublevelComponent O K A f a V)
    (cf : ContinuousOn f O) {b : ℝ} (hb : b < a) :
    IsCompact {x | x ∈ V ∧ f x ≤ b} := by
  have eq : {x | x ∈ V ∧ f x ≤ b} = closure V ∩ f ⁻¹' Iic b := by
    refine Subset.antisymm (fun _ h => ⟨subset_closure h.1,h.2⟩) ?_
    intro x h
    refine ⟨?_,h.2⟩
    by_contra out
    have onEdge : x ∈ frontier V := d.isOpen.frontier_eq.symm ▸ ⟨h.1,out⟩
    exact (ne_of_lt (lt_of_le_of_lt h.2 hb)) (d.frontier_eq x onEdge)
  rw [eq]
  exact d.compact.of_isClosed_subset
    ((cf.mono d.inside).preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic)
    inter_subset_left

end Topology

section Complex
open InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {O K A V : Set E} {f : E → ℝ} {a : ℝ}

theorem ContinuousPSHOn.sub_const (p : ContinuousPSHOn O f) (a : ℝ) :
    ContinuousPSHOn O (fun x => f x - a) := by
  refine ⟨p.cont.sub continuousOn_const,?_⟩
  intro x v hv r hr inside h ch hh edge t ht
  exact sub_le_iff_le_add.mpr (p.compare x v hv r hr inside (fun z => h z + a)
    (ch.add continuousOn_const) (hh.add (harmonicOnNhd_const a))
    (fun z hz => sub_le_iff_le_add.mp (edge z hz)) t ht)

/-- A continuous negative PSH exhaustion. Compactness is asserted only
below zero, with no smoothness conclusion for the defining function. -/
theorem SublevelComponent.negative_exhaustion (d : SublevelComponent O K A f a V)
    (p : ContinuousPSHOn O f) :
    ContinuousPSHOn V (fun x => f x - a) ∧ (∀ x ∈ V, f x - a < 0) ∧
      ∀ c : ℝ, c < 0 → IsCompact {x | x ∈ V ∧ f x - a ≤ c} := by
  refine ⟨(p.sub_const a).mono (fun _ hx => (d.sublevel hx).1),
    fun _ hx => sub_neg.mpr (d.sublevel hx).2, fun c hc => ?_⟩
  simp only [sub_le_iff_le_add]
  exact d.compact_sublevel p.cont (add_lt_of_neg_left a hc)

end Complex
end Kahler
