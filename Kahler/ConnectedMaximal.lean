module

public import Kahler.CompactMaximal
import Kahler.Pluripotential.PSHPasting
import Mathlib.Topology.Connected.LocallyConnected

/-! # Maximality on an open set from maximality on domains

A compact exceptional set pulls back to a compact set on each connected
component because the component is relatively closed. For the measure
direction, second countability turns local vanishing into global vanishing.
-/

@[expose] public section
namespace Kahler.InverseCapacity
open Set MeasureTheory Topology

/-- Compact comparison descends to any open subset. The comparison
competitor on the smaller set need only be defined there. -/
theorem CompactMaximal.restrict {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [LocallyCompactSpace E] {D V : Set E} {v : D → ℝ}
    (h : CompactMaximal (boundedPSH D) v) (p : boundedPSH D v)
    (od : IsOpen D) (ov : IsOpen V) (s : V ⊆ D) :
    CompactMaximal (boundedPSH V) (v ∘ inclusion s) := by
  have whole := CompactMaximal.to_local (Subset.refl D) (u := v) h (p.pasting od)
  apply MaximalOn.to_compact od ov s
  intro U ou cu _
  exact whole U ou cu (fun x _ => ⟨x,rfl⟩)

/-- The bounded-competitor criterion on nonempty connected open sets. -/
def ConnectedMaximality (m : ℕ) : Prop :=
  ∀ Ω : Set (Fin m → ℂ), IsOpen Ω → IsConnected Ω → ∀ v, boundedPSH Ω v →
    ∀ μ, IsLocalMA v μ → (CompactMaximal (boundedPSH Ω) v ↔ μ univ = 0)

variable {m : ℕ}

/-- Transfer both the criterion and its measure to the component
containing a given point. The component is taken inside the open set. -/
theorem ConnectedMaximality.on_component (ref : ConnectedMaximality m)
    {Ω : Set (Fin m → ℂ)} {v : Ω → ℝ} {μ : Measure Ω}
    (op : IsOpen Ω) (p : boundedPSH Ω v) (ma : IsLocalMA v μ) (x : Ω) :
    ∃ V, ∃ s : V ⊆ Ω, IsOpen V ∧ range (inclusion s) = connectedComponent x ∧
      (CompactMaximal (boundedPSH V) (v ∘ inclusion s) ↔ μ (connectedComponent x) = 0) := by
  let := op.locallyConnectedSpace
  let V := (Subtype.val : Ω → _) '' connectedComponent x
  have ov : IsOpen V := op.isOpenMap_subtypeVal _ isOpen_connectedComponent
  have cv : IsConnected V := isConnected_connectedComponent.image _ continuous_subtypeVal.continuousOn
  have s : V ⊆ Ω := by rintro _ ⟨z,_,rfl⟩; exact z.property
  have eq : range (inclusion s) = connectedComponent x := by
    rw [range_inclusion]
    exact preimage_image_eq _ Subtype.val_injective
  have emb := (IsOpenEmbedding.inclusion s (ov.preimage continuous_subtypeVal)).measurableEmbedding
  have cmp := ref V ov cv _ (p.restrict s) _ (ma.restrict ov s)
  rw [emb.comap_apply,image_univ,eq] at cmp
  exact ⟨V,s,ov,eq,cmp⟩

/-- No connectedness or nonemptiness of the open set is needed. -/
theorem ConnectedMaximality.toLocal (ref : ConnectedMaximality m) : LocalMaximality m := by
  intro Ω op v p μ ma
  let := op.locallyConnectedSpace
  constructor
  · intro h
    refine measure_null_of_locally_null _ fun x _ => ?_
    obtain ⟨V,s,ov,_,cmp⟩ := ref.on_component op p ma x
    exact ⟨connectedComponent x, mem_nhdsWithin_of_mem_nhds
      (isOpen_connectedComponent.mem_nhds mem_connectedComponent),
      cmp.mp (h.restrict p op ov s)⟩
  · intro hz w pw K ck out x
    obtain ⟨V,s,_,eq,cmp⟩ := ref.on_component op p ma x
    have emb : IsClosedEmbedding (inclusion s) := by
      apply IsClosedEmbedding.inclusion
      change IsClosed {z : Ω | z.val ∈ V}
      rw [← range_inclusion s,eq]
      exact isClosed_connectedComponent
    have h := cmp.mpr (measure_mono_null (subset_univ _) hz)
    obtain ⟨z,hz'⟩ := show x ∈ range (inclusion s) by rw [eq]; exact mem_connectedComponent
    rw [← hz']
    exact h _ (pw.restrict s) _ (emb.isCompact_preimage ck) (fun y hy => out _ hy) z

end Kahler.InverseCapacity
