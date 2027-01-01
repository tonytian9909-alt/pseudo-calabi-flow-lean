module

public import Kahler.PathDistance.MabuchiOrbit
public import Kahler.PathDistance.MabuchiSeparation

/-! # Uniqueness of a nearest normalized orbit element

Separation follows from the unit-volume Darvas inequality. When the
target itself belongs to the orbit, neither a midpoint nor a compact
parametrization is needed. For an arbitrary target the midpoint
comparison is stated separately from the compactness criterion.
-/
@[expose] public section
namespace Kahler.ComplexCover.Form.LocallyKahler
open Set

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [MetricSpace M]
  [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : ComplexCover ι κ M} {G : a.Form} (h : G.LocallyKahler)
  (hn : 0 < Fintype.card ι) (ref : G.unitWedge.DarvasPathBound)
  {f g : M → ℝ}

include h hn ref

theorem nearest_iff_of_mem_orbitSlice (hg : g ∈ G.orbitSlice f) {ρ : M → ℝ} :
    (ρ ∈ G.orbitSlice f ∧ ∀ x ∈ G.orbitSlice f, G.distanceL2 g ρ ≤ G.distanceL2 g x) ↔
      ρ = g := by
  have d := h.distanceL2_pseudoMetricOn
  constructor
  · rintro ⟨mem,near⟩
    have zero := le_antisymm ((near _ hg).trans_eq (d.diag hg.1)) (d.nonneg hg.1 mem.1)
    exact (h.eq_of_distanceL2_eq_zero hn ref hg.1.1 mem.1.1 zero).symm
  · rintro rfl
    exact ⟨hg,fun _ hx => (d.diag hg.1).trans_le (d.nonneg hg.1 hx.1)⟩

/-- The minimizer is unique as a potential. Different parameters or
automorphisms may realize that potential. -/
theorem existsUnique_nearest_of_orbit_cover {E : Type*} [TopologicalSpace E]
    {K : Set E} {Φ : E → C(M,ℝ)} (hf : f ∈ G.energySlice) (hg : g ∈ G.energySlice)
    (compact : IsCompact K) (ct : ContinuousOn Φ K)
    (maps : ∀ v ∈ K, ⇑(Φ v) ∈ G.orbitSlice f)
    (cover : ∀ x ∈ G.orbitSlice f, G.distanceL1 f x ≤ 2 * G.distanceL2 f g →
      ∃ v ∈ K, ⇑(Φ v) = x)
    (mid : ∀ x ∈ G.orbitSlice f, ∀ y ∈ G.orbitSlice f, ∃ m ∈ G.orbitSlice f,
      G.distanceL2 g m ^ 2 ≤ (G.distanceL2 g x ^ 2 + G.distanceL2 g y ^ 2) / 2 -
        G.distanceL2 x y ^ 2 / 4) :
    ∃! ρ, ρ ∈ G.orbitSlice f ∧ ∀ x ∈ G.orbitSlice f, G.distanceL2 g ρ ≤ G.distanceL2 g x := by
  obtain ⟨v,hv,near,_⟩ := h.exists_nearest_of_orbit_cover hf hg compact ct maps cover
  refine ⟨Φ v,⟨maps v hv,near⟩,fun x hx => ?_⟩
  exact h.distanceL2_pseudoMetricOn.nearest_unique (O := G.orbitSlice f) hg
    (fun _ hm => hm.1)
    (fun _ hu _ hw => h.eq_of_distanceL2_eq_zero hn ref hu.1.1 hw.1.1)
    mid hx.1 (maps v hv) hx.2 near

end Kahler.ComplexCover.Form.LocallyKahler
