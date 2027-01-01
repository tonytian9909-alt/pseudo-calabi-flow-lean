module

public import Kahler.PathDistance.MabuchiOrbit

/-! # Projection using compact covers of bounded parts of an orbit

The compact sets consist of continuous potentials in the uniform topology.
A set may contain additional orbit elements outside the given d₁ ball.
The projection minimizes the d₂ distance. Compactness of these covers
is a separate static hypothesis, independent of a flow.
-/
@[expose] public section
namespace Kahler.ComplexCover.Form
open Set

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace M]

/-- Each d₁-bounded part of the orbit sits in a compact family within
the same orbit. Only the potentials have to lie in a compact family. -/
def CompactOrbitBalls [TopologicalSpace M] {a : ComplexCover ι κ M}
    (G : a.Form) (f : M → ℝ) : Prop :=
  ∀ D : ℝ, ∃ K : Set C(M,ℝ), IsCompact K ∧ (∀ v ∈ K, ⇑v ∈ G.orbitSlice f) ∧
    ∀ x ∈ G.orbitSlice f, G.distanceL1 f x ≤ D → ∃ v ∈ K, ⇑v = x

namespace LocallyKahler
variable [Fintype κ]

/-- Restriction to the primitive atlas leaves each covering family unchanged. -/
theorem compactOrbitBalls_iff [TopologicalSpace M] [CompactSpace M] [BorelSpace M]
    {a : ComplexCover ι κ M} {G : a.Form} (h : G.LocallyKahler) {f : M → ℝ}
    (hf : a.SmoothScalar f) :
    (Form.metric h.potential).CompactOrbitBalls f ↔ G.CompactOrbitBalls f := by
  simp only [CompactOrbitBalls,h.orbitSlice_eq hf,h.distanceL1_eq]

variable [MetricSpace M] [CompactSpace M] [BorelSpace M] [Nonempty M]
  {a : ComplexCover ι κ M} {G : a.Form} (h : G.LocallyKahler) {f g : M → ℝ}
include h

/-- Only the cover at radius 2 d₂(f,g) is needed for this particular target. -/
theorem exists_nearest_of_compact_orbit_balls (hf : f ∈ G.energySlice) (hg : g ∈ G.energySlice)
    (compact : G.CompactOrbitBalls f) :
    ∃ ρ ∈ G.orbitSlice f, (∀ x ∈ G.orbitSlice f, G.distanceL2 g ρ ≤ G.distanceL2 g x) ∧
      G.distanceL2 f ρ ≤ 2 * G.distanceL2 f g := by
  obtain ⟨K,hK,maps,cover⟩ := compact (2 * G.distanceL2 f g)
  obtain ⟨v,hv,near,rad⟩ := h.exists_nearest_of_orbit_cover (Φ := id) hf hg
    hK continuousOn_id maps cover
  exact ⟨v,maps v hv,near,rad⟩

/-- Chen–Zheng (7.6) for an arbitrary normalized base point. One
representative minimizes in both volume conventions. -/
theorem exists_nearest_of_compact_orbit_balls_le (hf : f ∈ G.energySlice) (hg : g ∈ G.energySlice)
    (compact : G.CompactOrbitBalls f) {ε : ℝ} (bound : ∀ x, |g x - f x| ≤ ε) :
    ∃ ρ ∈ G.orbitSlice f, (∀ x ∈ G.orbitSlice f, G.distanceL2 g ρ ≤ G.distanceL2 g x) ∧
      (∀ x ∈ G.orbitSlice f, G.distanceTopL2 g ρ ≤ G.distanceTopL2 g x) ∧
      G.distanceL2 f ρ ≤ 2 * ε ∧ G.distanceTopL2 f ρ ≤ Real.sqrt G.topMass * (2 * ε) := by
  obtain ⟨ρ,mem,near,rad⟩ := h.exists_nearest_of_compact_orbit_balls hf hg compact
  have cap := rad.trans (mul_le_mul_of_nonneg_left (h.distanceL2_le hf hg bound) zero_le_two)
  refine ⟨ρ,mem,near,?_,cap,?_⟩
  · intro x hx
    rw [h.distanceTopL2_eq_sqrt_mul,h.distanceTopL2_eq_sqrt_mul]
    exact mul_le_mul_of_nonneg_left (near x hx) (Real.sqrt_nonneg _)
  · rw [h.distanceTopL2_eq_sqrt_mul]
    exact mul_le_mul_of_nonneg_left cap (Real.sqrt_nonneg _)

end LocallyKahler
end Kahler.ComplexCover.Form
