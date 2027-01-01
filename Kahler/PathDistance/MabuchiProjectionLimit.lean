module

public import Kahler.PathDistance.CompactOrbitProjection
public import Kahler.PathDistance.MabuchiSeparation
import Kahler.EnergyOrigin

/-! # Uniform convergence of nearest orbit points

The metric step in Chen–Zheng §7 uses only comparison with the limiting
orbit point. The choices need not be unique or vary continuously.
-/
@[expose] public section
namespace Kahler.ComplexCover.Form.LocallyKahler
open Set Filter
open scoped Topology

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [MetricSpace M]
  [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : ComplexCover ι κ M} {G : a.Form} (h : G.LocallyKahler)
  (hn : 0 < Fintype.card ι) (lo : G.unitWedge.DarvasPathBound)
include h hn lo

/-- On an orbit with compact covers of its bounded parts, convergence
in d₂ to a smooth normalized potential implies uniform convergence.
The limit is not assumed to belong to the orbit. -/
theorem tendsto_uniform_of_orbit_distanceL2 {f : M → ℝ} (hf : f ∈ G.energySlice)
    (compact : G.CompactOrbitBalls f) {I : Type*} {l : Filter I}
    {ρ : I → C(M,ℝ)} {ψ : C(M,ℝ)} (hψ : ⇑ψ ∈ G.energySlice)
    (ev : ∀ᶠ i in l, ⇑(ρ i) ∈ G.orbitSlice f)
    (lim : Tendsto (fun i => G.distanceL2 ψ (ρ i)) l (𝓝 0)) : Tendsto ρ l (𝓝 ψ) := by
  have d := h.distanceL2_pseudoMetricOn
  obtain ⟨K,hK,maps,cover⟩ := compact (G.distanceL2 f ψ + 1)
  have mem : ∀ᶠ i in l, ρ i ∈ K := by
    filter_upwards [ev,lim.eventually (gt_mem_nhds zero_lt_one)] with i hi small
    have bound := (h.distanceL1_le_distanceL2 hf.1 hi.1.1).trans
      ((d.triangle hf hψ hi.1).trans (add_le_add le_rfl small.le))
    obtain ⟨v,hv,eq⟩ := cover _ hi bound
    exact ContinuousMap.coe_injective eq ▸ hv
  have cont : ContinuousOn (fun v : C(M,ℝ) => G.distanceL2 ψ v) K :=
    d.continuousOn_dist (Φ := fun v : C(M,ℝ) => ⇑v) hψ (fun _ hv => (maps _ hv).1)
      fun v hv => h.continuousWithinAt_distanceL2 (Φ := id)
        (fun w hw => (maps w hw).1) hv continuousWithinAt_id
  refine hK.tendsto_nhds_of_unique_mapClusterPt mem ?_
  intro v hv pt
  have := pt.clusterPt.neBot
  have cut : 𝓝 v ⊓ map ρ l ≤ 𝓝[K] v :=
    inf_le_inf_left _ (le_principal_iff.mpr (mem_map.mpr mem))
  have test : Tendsto (fun w : C(M,ℝ) => G.distanceL2 ψ w) (map ρ l) (𝓝 0) :=
    tendsto_map' lim
  have zero := tendsto_nhds_unique ((cont v hv).mono_left cut) (test.mono_left inf_le_right)
  exact ContinuousMap.coe_injective (h.eq_of_distanceL2_eq_zero hn lo hψ.1
    (maps v hv).1.1 zero).symm

/-- If the targets converge uniformly to an orbit point, so do all
choices of d₂-nearest points in that orbit. -/
theorem tendsto_nearest_uniform (compact : G.CompactOrbitBalls 0)
    {I : Type*} {l : Filter I} {φ ρ : I → C(M,ℝ)} {ψ : C(M,ℝ)}
    (hψ : ⇑ψ ∈ G.orbitSlice 0) (lim : Tendsto φ l (𝓝 ψ))
    (ev : ∀ᶠ i in l, ⇑(φ i) ∈ G.energySlice ∧ ⇑(ρ i) ∈ G.orbitSlice 0 ∧
      ∀ y ∈ G.orbitSlice 0, G.distanceL2 (φ i) (ρ i) ≤ G.distanceL2 (φ i) y) :
    Tendsto ρ l (𝓝 ψ) := by
  have d := h.distanceL2_pseudoMetricOn
  refine h.tendsto_uniform_of_orbit_distanceL2 hn lo h.zero_mem_energySlice compact hψ.1
    (ev.mono fun _ hi => hi.2.1) ?_
  have small : Tendsto (fun i => 2 * dist (φ i) ψ) l (𝓝 0) := by
    simpa using (lim.dist (tendsto_const_nhds (x := ψ))).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small
    (ev.mono fun _ hi => d.nonneg hψ.1 hi.2.1.1) ?_
  filter_upwards [ev] with i hi
  refine (d.radius hψ.1 hi.1 hi.2.1.1 (hi.2.2 _ hψ)).trans
    (mul_le_mul_of_nonneg_left (h.distanceL2_le hψ.1 hi.1 ?_) zero_le_two)
  intro x
  rw [← Real.dist_eq]
  exact ContinuousMap.dist_apply_le_dist x

end Kahler.ComplexCover.Form.LocallyKahler
