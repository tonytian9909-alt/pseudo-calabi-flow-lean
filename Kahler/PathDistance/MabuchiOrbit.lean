module

public import Kahler.PathDistance.MabuchiSliceMetric
public import Kahler.LocalProper
import Kahler.CoverMapComposition

/-! # A compactness criterion for the projection in Chen–Zheng §7

For comparison at g it suffices to parametrize those orbit elements
whose d₁ distance to the base does not exceed twice its d₂ distance
to g. Uniform convergence of the parametrized potentials suffices.
No continuity in a path metric is assumed.
-/
@[expose] public section
namespace Kahler.ComplexCover.Form.LocallyKahler
open Set Filter MeasureTheory
open scoped Topology

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [MetricSpace M]
  [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M]
  {a : ComplexCover ι κ M} {G : a.Form} (h : G.LocallyKahler)
  {f g : M → ℝ}
include h

theorem self_mem_orbitSlice (hf : f ∈ G.energySlice) : f ∈ G.orbitSlice f := by
  rw [← h.orbitSlice_eq hf.1.charts]
  rw [← h.energySlice_eq] at hf
  obtain ⟨_,u,p,_⟩ := (Form.mem_energySlice_iff (volume : Measure (ι → ℂ))).mp hf
  refine (p.mem_orbitSlice_iff p).mpr ⟨hf,1,?_⟩
  rw [show (fun x : M => (1 : h.atlas.Aut₀)⁻¹ • x) = id by ext; simp]
  exact u.metricPull_id

variable {E : Type*} [TopologicalSpace E] {K : Set E} {Φ : E → C(M,ℝ)}

theorem continuousWithinAt_distanceL2 (sub : ∀ v ∈ K, ⇑(Φ v) ∈ G.energySlice)
    {v : E} (hv : v ∈ K) (ct : ContinuousWithinAt Φ K v) :
    ContinuousWithinAt (fun w => G.distanceL2 (Φ w) (Φ v)) K v := by
  have d := h.distanceL2_pseudoMetricOn
  rw [ContinuousWithinAt, d.diag (sub v hv)]
  have tend : Tendsto (fun w => dist (Φ v) (Φ w)) (𝓝[K] v) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := Φ v)).dist ct
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tend ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with w hw
    exact d.nonneg (sub w hw) (sub v hv)
  · filter_upwards [self_mem_nhdsWithin] with w hw
    exact h.distanceL2_le (sub w hw) (sub v hv) fun x => by
      rw [← Real.dist_eq]
      exact ContinuousMap.dist_apply_le_dist x

/-- The compact image may also contain distant orbit elements. Only the
part of the orbit in a specified d₁ ball has to be covered. -/
theorem exists_nearest_of_orbit_cover (hf : f ∈ G.energySlice) (hg : g ∈ G.energySlice)
    (compact : IsCompact K) (ct : ContinuousOn Φ K)
    (maps : ∀ v ∈ K, ⇑(Φ v) ∈ G.orbitSlice f)
    (cover : ∀ x ∈ G.orbitSlice f, G.distanceL1 f x ≤ 2 * G.distanceL2 f g →
      ∃ v ∈ K, ⇑(Φ v) = x) :
    ∃ v ∈ K, (∀ x ∈ G.orbitSlice f, G.distanceL2 g (Φ v) ≤ G.distanceL2 g x) ∧
      G.distanceL2 f (Φ v) ≤ 2 * G.distanceL2 f g := by
  have d := h.distanceL2_pseudoMetricOn
  have base := h.self_mem_orbitSlice hf
  obtain ⟨v,hv,minimal⟩ := d.exists_nearest_of_compact (Φ := fun w => ⇑(Φ w)) hg base
    (fun _ hx => hx.1) compact (fun _ hw => maps _ hw)
    (fun w hw => h.continuousWithinAt_distanceL2 (fun u hu => (maps u hu).1) hw (ct w hw))
    (fun x hx bound => cover x hx ((h.distanceL1_le_distanceL2 hf.1 hx.1.1).trans bound))
  exact ⟨v,hv,minimal,d.radius hf hg (maps v hv).1 (minimal _ base)⟩

end Kahler.ComplexCover.Form.LocallyKahler
