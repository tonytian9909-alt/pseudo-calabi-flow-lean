module

public import PCF.Stability.StabilityOrbit

/-! # Uniform bounds on low energy sublevels

Only the first coordinate ranges over a compact set. The second may
vary along the filter without any topology or continuous selection.
-/
@[expose] public section
namespace PCF.ParabolicTheory.Stability
open Set Filter
open scoped Topology

/-- A single threshold works for every admissible choice in each fibre,
including when some fibres are empty. -/
theorem small_on_sublevel {T S : Type*} [TopologicalSpace T] {K : Set T}
    {E : T → ℝ} {P : T → S → Prop} {F : T → S → ℝ}
    (compact : IsCompact K) (cont : ContinuousOn E K)
    (vanish : ∀ t ∈ K, E t ≤ 0 → ∀ l : Filter (T × S), Tendsto Prod.fst l (𝓝 t) →
      (∀ᶠ i in l, i.1 ∈ K ∧ P i.1 i.2) → Tendsto (fun i => F i.1 i.2) l (𝓝 0))
    {ε : ℝ} (pos : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ K, E t ≤ δ → ∀ s, P t s → F t s < ε := by
  let U := {x | x ∈ K → ∀ s, P x s → F x s < ε}
  let A := {i : T × S | i.1 ∈ K ∧ P i.1 i.2}
  have near (t) (ht : t ∈ K) (he : E t ≤ 0) : t ∈ interior U := by
    have limit := vanish t ht he (comap Prod.fst (𝓝 t) ⊓ 𝓟 A)
      (tendsto_comap.mono_left inf_le_left) ((eventually_mem_principal A).filter_mono inf_le_right)
    have small := eventually_comap.mp (eventually_inf_principal.mp (limit.eventually
      (gt_mem_nhds pos)))
    exact mem_interior_iff_mem_nhds.mpr (small.mono fun x hx hK s hs => hx (x,s) rfl ⟨hK,hs⟩)
  obtain ⟨δ,hδ,low⟩ := low_energy compact cont isOpen_interior near
  exact ⟨δ,hδ,fun t ht he => interior_subset (low t ht he) ht⟩

end PCF.ParabolicTheory.Stability
