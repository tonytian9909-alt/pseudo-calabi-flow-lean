module

public import Kahler.PathDistance.MabuchiNearest
public import Kahler.PathDistance.MabuchiProjectionLimit
public import Kahler.PathDistance.NearestVariation

/-! # The nearest-point map on normalized smooth potentials

The output is a potential. An automorphism realizing that potential is
chosen separately. The domain excludes inadmissible functions.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Form
open Set Filter
open scoped Topology

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι]

section
variable [TopologicalSpace M] [MeasurableSpace M] {a : ComplexCover ι κ M}

/-- The graph is characterized by the minimum test. The squared gap
gives quantitative control as the target varies. -/
structure OrbitProjection (G : a.Form) where
  point : ↥G.energySlice → M → ℝ
  eq_iff : ∀ u ρ, point u = ρ ↔ ρ ∈ G.orbitSlice 0 ∧
    ∀ y ∈ G.orbitSlice 0, G.distanceL2 u.val ρ ≤ G.distanceL2 u.val y
  gap : ∀ u y, y ∈ G.orbitSlice 0 →
    G.distanceL2 u.val (point u) ^ 2 + G.distanceL2 (point u) y ^ 2 ≤
      G.distanceL2 u.val y ^ 2

namespace OrbitProjection
variable {G : a.Form} (P : G.OrbitProjection)

theorem mem (u : ↥G.energySlice) : P.point u ∈ G.orbitSlice 0 :=
  ((P.eq_iff u _).mp rfl).1

theorem nearest (u : ↥G.energySlice) :
    ∀ y ∈ G.orbitSlice 0, G.distanceL2 u.val (P.point u) ≤ G.distanceL2 u.val y :=
  ((P.eq_iff u _).mp rfl).2

/-- All choices of witnesses and compact covers give the same function. -/
theorem point_eq (Q : G.OrbitProjection) : P.point = Q.point :=
  funext fun u => (P.eq_iff u _).mpr ⟨Q.mem u, Q.nearest u⟩

def project (u : ↥G.energySlice) : ↥G.energySlice := ⟨P.point u, (P.mem u).1⟩

end OrbitProjection
end

variable [Fintype κ] [MetricSpace M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] {a : ComplexCover ι κ M} {G : a.Form}

/-- Supply compactness only to construct a minimizer. The geodesic
references give uniqueness and the squared gap. -/
def LocallyKahler.orbitProjection (h : G.LocallyKahler) (hn : 0 < Fintype.card ι)
    (crit : G.ConstantScalar) (geo : G.GeodesicReferences)
    (lo : G.unitWedge.DarvasPathBound) (compact : G.CompactOrbitBalls 0) :
    G.OrbitProjection := by
  let ex := fun u : ↥G.energySlice =>
    h.existsUnique_nearest_cscK hn crit geo u.property lo compact
  let f := fun u => (ex u).exists.choose
  have spec := fun u => (ex u).exists.choose_spec
  refine ⟨f, fun u ρ => ?_, fun u y hy => ?_⟩
  · exact ⟨fun eq => eq ▸ spec u, fun hy => (ex u).unique (spec u) hy⟩
  · exact h.orbit_pythagorean hn crit geo u.property (spec u).1 (spec u).2 hy

namespace OrbitProjection
variable (P : G.OrbitProjection) (h : G.LocallyKahler)
include h

theorem fixed_iff (u : ↥G.energySlice) : P.project u = u ↔ u.val ∈ G.orbitSlice 0 := by
  rw [Subtype.ext_iff]
  change P.point u = u.val ↔ _
  rw [P.eq_iff]
  exact ⟨And.left, fun hu => ⟨hu, fun _ hy =>
    (h.distanceL2_pseudoMetricOn.diag u.property).trans_le
      (h.distanceL2_pseudoMetricOn.nonneg u.property hy.1)⟩⟩

theorem idempotent : ∀ u, P.project (P.project u) = P.project u :=
  fun u => (P.fixed_iff h _).mpr (P.mem u)

theorem residual_lipschitz (u v : ↥G.energySlice) :
    |G.distanceL2 u.val (P.point u) - G.distanceL2 v.val (P.point v)| ≤
      G.distanceL2 u.val v.val :=
  h.distanceL2_pseudoMetricOn.nearest_value_lipschitz (O := G.orbitSlice 0)
    (fun _ hy => hy.1) u.property v.property (P.mem u) (P.mem v) (P.nearest u) (P.nearest v)

theorem variation_sq (u v : ↥G.energySlice) :
    G.distanceL2 (P.point u) (P.point v) ^ 2 ≤ 4 * G.distanceL2 u.val v.val *
      (G.distanceL2 u.val (P.point u) + G.distanceL2 u.val v.val) :=
  h.distanceL2_pseudoMetricOn.nearest_variation_sq (O := G.orbitSlice 0)
    (fun _ hy => hy.1) u.property v.property (P.mem u) (P.mem v) (P.gap u) (P.nearest v)

/-- The projected potential viewed in the uniform topology. -/
def asContinuous (P : G.OrbitProjection) (h : G.LocallyKahler)
    (u : ↥G.energySlice) : C(M,ℝ) := by
  refine ⟨P.point u, ?_⟩
  obtain ⟨_,_,rep⟩ := smoothPotential_one_iff.mp (h.smoothPotential_iff.mpr (P.mem u).1.1)
  exact rep.continuousPSH.continuous

/-- The limiting target may lie outside the orbit. Compact orbit balls
upgrade convergence in the path distance to uniform convergence. -/
theorem tendsto_uniform (hn : 0 < Fintype.card ι) (lo : G.unitWedge.DarvasPathBound)
    (compact : G.CompactOrbitBalls 0) {I : Type*} {l : Filter I}
    {v : I → ↥G.energySlice} {u : ↥G.energySlice}
    (lim : Tendsto (fun i => G.distanceL2 u.val (v i).val) l (𝓝 0)) :
    Tendsto (fun i => P.asContinuous h (v i)) l (𝓝 (P.asContinuous h u)) := by
  have close := h.distanceL2_pseudoMetricOn.tendsto_nearest_of_tendsto
    (O := G.orbitSlice 0) (y := fun i => (v i).val) (q := fun i => P.point (v i))
    (fun _ hy => hy.1) u.property (P.mem u) (P.gap u)
    (Eventually.of_forall fun i => ⟨(v i).property, P.mem _, P.nearest _⟩) lim
  exact h.tendsto_uniform_of_orbit_distanceL2 hn lo h.zero_mem_energySlice compact
    (P.mem u).1 (Eventually.of_forall fun i => P.mem (v i)) close

theorem continuous (hn : 0 < Fintype.card ι) (lo : G.unitWedge.DarvasPathBound)
    (compact : G.CompactOrbitBalls 0) :
    Continuous (fun u : {f : C(M,ℝ) // ⇑f ∈ G.energySlice} =>
      P.asContinuous h ⟨u.val, u.property⟩) := by
  refine continuous_iff_continuousAt.mpr fun u => ?_
  apply P.tendsto_uniform h hn lo compact
    (v := fun v : {f : C(M,ℝ) // ⇑f ∈ G.energySlice} => ⟨v.val,v.property⟩)
    (u := ⟨u.val,u.property⟩)
  refine squeeze_zero (fun v => h.distanceL2_pseudoMetricOn.nonneg u.property v.property)
    (fun v => h.distanceL2_le u.property v.property (ε := dist v.val u.val) ?_) ?_
  · intro x
    rw [← Real.dist_eq]
    exact ContinuousMap.dist_apply_le_dist x
  · simpa using (continuous_subtypeVal.tendsto u).dist (tendsto_const_nhds (x := u.val))

end OrbitProjection
end Kahler.ComplexCover.Form
