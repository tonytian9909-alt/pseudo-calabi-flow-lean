module

public import Kahler.EnergyOrigin
public import Kahler.PathDistance.MabuchiOrbitSegment
public import Kahler.PathDistance.MabuchiOrbitUnique
public import Kahler.PathDistance.OrbitPythagorean
public import Kahler.PathDistance.CompactOrbitProjection
public import Kahler.PathDistance.MabuchiVolumeUnit

/-! # Static metric projection onto the normalized cscK orbit

Compactness is needed for existence only. The comparison and the
estimate for minimizing families hold for any given minimizer.
-/
@[expose] public section
namespace Kahler.ComplexCover.Form
open Set Filter
open scoped Topology

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [MetricSpace M]
  [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : ComplexCover ι κ M} {G : a.Form}

namespace LocallyKahler
variable (h : G.LocallyKahler) (hn : 0 < Fintype.card ι) (crit : G.ConstantScalar)
  (refs : G.GeodesicReferences) {g ρ y : M → ℝ} (hg : g ∈ G.energySlice)

include h

/-- Strictly positive conversion, also when the potentials coincide. -/
theorem halfScaledDistance_le_iff_distanceL2 (f g v w : M → ℝ) :
    G.halfScaledDistance f g ≤ G.halfScaledDistance v w ↔ G.distanceL2 f g ≤ G.distanceL2 v w := by
  rw [G.halfScaledDistance_le_iff,h.distanceTopL2_eq_sqrt_mul,h.distanceTopL2_eq_sqrt_mul]
  have pos : 0 < G.topMass := h.topMass_eq.symm ▸ h.potential.topMass_pos
  exact mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr pos)

include hn crit refs hg

theorem orbit_comparison (x) (hx : x ∈ G.orbitSlice 0) (y) (hy : y ∈ G.orbitSlice 0) :
    ∃ m ∈ G.orbitSlice 0, G.distanceL2 g m ^ 2 ≤
      (G.distanceL2 g x ^ 2 + G.distanceL2 g y ^ 2) / 2 - G.distanceL2 x y ^ 2 / 4 := by
  obtain ⟨m,hm,_,_,est⟩ := h.orbit_midpoint hn crit refs.orbit refs.minimum refs.comparison hx hy
  exact ⟨m,hm,est g hg⟩

theorem existsUnique_nearest_cscK (ref : G.unitWedge.DarvasPathBound)
    (compact : G.CompactOrbitBalls 0) :
    ∃! ρ, ρ ∈ G.orbitSlice 0 ∧ ∀ y ∈ G.orbitSlice 0, G.distanceL2 g ρ ≤ G.distanceL2 g y := by
  obtain ⟨K,hK,maps,cover⟩ := compact (2 * G.distanceL2 0 g)
  exact h.existsUnique_nearest_of_orbit_cover (Φ := id) hn ref h.zero_mem_energySlice hg
    hK continuousOn_id maps cover (h.orbit_comparison hn crit refs hg)

/-- There is no Darvas lower bound, compactness or separation hypothesis here. -/
theorem orbit_pythagorean (mem : ρ ∈ G.orbitSlice 0)
    (near : ∀ x ∈ G.orbitSlice 0, G.distanceL2 g ρ ≤ G.distanceL2 g x) (hy : y ∈ G.orbitSlice 0) :
    G.distanceL2 g ρ ^ 2 + G.distanceL2 ρ y ^ 2 ≤ G.distanceL2 g y ^ 2 := by
  refine h.distanceL2_pseudoMetricOn.nearest_pythagorean (O := G.orbitSlice 0)
    hg (fun _ hx => hx.1) ?_ mem near hy
  intro u hu v hv
  obtain ⟨m,hm,l,r,est⟩ := h.orbit_midpoint hn crit refs.orbit refs.minimum refs.comparison hu hv
  exact ⟨m,hm,l,r,est g hg⟩

theorem orbit_pythagorean_halfScaled (mem : ρ ∈ G.orbitSlice 0)
    (near : ∀ x ∈ G.orbitSlice 0, G.halfScaledDistance g ρ ≤ G.halfScaledDistance g x)
    (hy : y ∈ G.orbitSlice 0) :
    G.halfScaledDistance g ρ ^ 2 + G.halfScaledDistance ρ y ^ 2 ≤ G.halfScaledDistance g y ^ 2 := by
  have est := h.orbit_pythagorean hn crit refs hg mem
    (fun x hx => (h.halfScaledDistance_le_iff_distanceL2 _ _ _ _).mp (near x hx)) hy
  simp only [h.halfScaledDistance_eq_distanceL2,mul_pow,← mul_add]
  exact mul_le_mul_of_nonneg_left est (sq_nonneg _)

theorem orbit_minimizing {I : Type*} {l : Filter I} {u : I → M → ℝ}
    (mem : ρ ∈ G.orbitSlice 0) (near : ∀ x ∈ G.orbitSlice 0, G.distanceL2 g ρ ≤ G.distanceL2 g x)
    (ev : ∀ᶠ i in l, u i ∈ G.orbitSlice 0)
    (lim : Tendsto (fun i => G.distanceL2 g (u i)) l (𝓝 (G.distanceL2 g ρ))) :
    Tendsto (fun i => G.distanceL2 ρ (u i)) l (𝓝 0) :=
  h.distanceL2_pseudoMetricOn.tendsto_nearest_of_minimizing (O := G.orbitSlice 0)
    hg (fun _ hx => hx.1) (h.orbit_comparison hn crit refs hg) mem near ev lim

end LocallyKahler
end Kahler.ComplexCover.Form
