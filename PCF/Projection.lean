module

public import Kahler.PathDistance.ProjectionLift
public import PCF.Stability.Projection.ManifoldOrbitUnique
public import PCF.Stability.Projection.ManifoldRecenterWindow
import Mathlib.Tactic.NormNum

/-! # Projection onto the cscK orbit and recentering

This is a separate entry point for the construction in Chen–Zheng §7.2.
It has no properness hypothesis. The geodesic references are needed to
construct the canonical projected potential. The choice of its lift is
fixed once for all subsequent estimates.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow
open Kahler MeasureTheory Kahler.Spatial PCF.Flow.ParabolicTheory
open scoped Manifold ContDiff

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] {n : ℕ}
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ X]
  {g : HermitianField (Fin n) X}

local notation "G" => g.toForm
local notation "A" => ComplexCover.of_manifold (Fin n) X

/-- On the original manifold the compact covers are theorems.
No choice of a minimizing potential or a lift enters the input. -/
def manifoldProjection (K : g.IsKahler) (hn : 0 < n)
    (crit : g.fullForm.ConstantScalar) :
    let h := K.toForm.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    GlobalReferences b h.smooth → (G).unitWedge.DarvasPathBound → (G).BermanUniqueness →
      (G).GeodesicReferences → (G).OrbitProjection := by
  intro h b
  let := b.chartMetric
  intro ref lo rigid geo
  exact h.orbitProjection (by simpa using hn) (K.constantScalar_iff.mp crit) geo lo
    (manifold_orbit_compact K hn crit ref lo rigid)

/-- Continuous retraction in the uniform topology. The fixed points
are precisely the normalized pullbacks of the reference metric. -/
theorem manifold_projection_retraction (K : g.IsKahler) (hn : 0 < n)
    (crit : g.fullForm.ConstantScalar) :
    let h := K.toForm.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    ∀ (ref : GlobalReferences b h.smooth) (lo : (G).unitWedge.DarvasPathBound)
      (rigid : (G).BermanUniqueness) (geo : (G).GeodesicReferences),
    let P := manifoldProjection K hn crit ref lo rigid geo
    (∀ u, P.project (P.project u) = P.project u) ∧
    (∀ u, P.project u = u ↔ u.val ∈ (G).orbitSlice 0) ∧
    Continuous (fun u : {f : C(X,ℝ) // ⇑f ∈ (G).energySlice} =>
      P.asContinuous h ⟨u.val, u.property⟩) := by
  intro h b
  let := b.chartMetric
  intro ref lo rigid geo P
  exact ⟨P.idempotent h, P.fixed_iff h, P.continuous h (by simpa using hn) lo
    (manifold_orbit_compact K hn crit ref lo rigid)⟩

/-- Keep one fixed projection and one fixed lift. The exponent and the
target are chosen after the constants. The squared gap allows the
radius R in place of 2R in the orbit bounds. -/
theorem manifold_projection_bounds (K : g.IsKahler) (hn : 0 < n)
    (crit : g.fullForm.ConstantScalar) (d : (A).Aut₀ → (A).Aut₀ → ℝ)
    (cont : ContinuousAt (d 1) 1) (tri : ∀ f g h, d f h ≤ d f g + d g h)
    (left : ∀ f g h, d (f * g) (f * h) = d g h) :
    let h := K.toForm.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    GlobalReferences b h.smooth → (G).unitWedge.DarvasPathBound →
    ∀ (R : ℝ) (k : ℕ), ∃ C L : ℝ, 0 < C ∧ 0 < L ∧
    ∀ (P : (G).OrbitProjection) (u : ↥(G).energySlice), ∀ ε ≤ R,
      (∀ x, |u.val x| ≤ ε) → (G).distanceL2 0 (P.point u) ≤ ε ∧ d 1 (P.lift u) ≤ L ∧
      ∀ α : ℝ, 0 ≤ α → α ≤ 1 → ∀ i, Bound α (Metric.ball 0 1) (C * ε) k
        (h.atlas.ballRefinement.localScalar (P.point u) i) := by
  intro h b
  let := b.chartMetric
  intro ref lo R k
  have bounds := orbit_bounds_of_form h hn (K.constantScalar_iff.mp crit) ref
    b.chartMetric_background lo R
  obtain ⟨C,hc,size⟩ := bounds.holder h k
  obtain ⟨L,hl,group⟩ := bounds.group_bound h hn b.chartMetric_background d cont tri left
  refine ⟨C,L,hc,hl,fun P u ε small cap => ?_⟩
  have zero := h.zero_mem_energySlice
  have D := h.distanceL2_pseudoMetricOn
  have mem := P.mem u
  have cmp := P.gap u 0 (h.self_mem_orbitSlice zero)
  have rad : (G).distanceL2 0 (P.point u) ≤ ε := by
    rw [D.symm zero mem.1]
    have est := (sq_le_sq₀ (D.nonneg mem.1 zero) (D.nonneg u.property zero)).mp
      ((le_add_of_nonneg_left (sq_nonneg _)).trans cmp)
    rw [D.symm u.property zero] at est
    exact est.trans (h.distanceL2_le zero u.property (fun x => by simpa using cap x))
  exact ⟨rad,group _ mem (rad.trans small) _ (P.pull u),fun α ha upper i =>
    (size _ mem (rad.trans small) α ha upper i).mono Set.Subset.rfl
      (mul_le_mul_of_nonneg_left rad hc.le)⟩

/-- The same inverse lift gives zero projected potential, exact K-energy
and the uniform positive-time estimate. Take k = 2 for the restart.
The threshold is independent of the projection and of the time origin. -/
def ProjectionWindow (K : g.IsKahler) (hn : 0 < n) : Prop :=
    let h := K.toForm.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    ∀ ref : GlobalReferences b h.smooth, FormLimitReferences (G) →
    let d := ref.data hn b.chartMetric_background volume (by norm_num) (by norm_num)
      (GlobalReferences.exponents hn).1 (GlobalReferences.gap hn)
    let m := d.cover.model
    ∀ L : ℝ, 0 ≤ L → ∀ τ : ℝ, 0 < τ → ∀ k : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ P : (G).OrbitProjection,
    ∀ x ∈ interiorStates m {u | ∀ p, |m.F u p| ≤ L} τ, (G).kEnergy x.val ≤ δ →
    ∃ hu : x.val ∈ (G).energySlice,
      let u : ↥(G).energySlice := ⟨x.val,hu⟩
      let w := P.recenter u
      ∃ hw : w ∈ (G).energySlice, P.point ⟨w,hw⟩ = 0 ∧
        (G).distanceL2 w 0 = (G).distanceL2 x.val (P.point u) ∧
        (G).kEnergy w = (G).kEnergy x.val ∧
        ∀ α : ℝ, 0 ≤ α → α ≤ 1 → ∀ i, Bound α (Metric.ball 0 1) ε k
          (h.atlas.ballRefinement.localScalar w i)

/-- The low-energy estimate in the gauge selected by the nearest-point map. -/
theorem manifold_projection_window (K : g.IsKahler) (hn : 0 < n)
    (crit : g.fullForm.ConstantScalar) : ProjectionWindow K hn := by
  unfold ProjectionWindow
  intro h b
  let := b.chartMetric
  intro ref extra d m L hL τ ht k ε pos
  let U := {u | ∀ p, |m.F u p| ≤ L}
  have bound : m.FBound U := ⟨L,hL,fun _ hu => hu⟩
  have dim : 0 < Fintype.card (Fin n) := by simpa using hn
  have cs := K.constantScalar_iff.mp crit
  obtain ⟨δ,hδ,small⟩ := recenter_window h hn cs ref b.chartMetric_background extra
    U bound τ ht k ε pos
  refine ⟨δ,hδ,?_⟩
  intro P x hx low
  refine ⟨(original_window_state h x).1,?_⟩
  intro u w
  obtain ⟨hw,center,dist⟩ := P.centered h u
  refine ⟨hw,center,dist,P.energy h dim cs extra.minimum u,?_⟩
  exact small x hx low _ (P.mem u)
    (fun y hy => (h.halfScaledDistance_le_iff_distanceL2 _ _ _ _).mpr (P.nearest u y hy))
    (P.lift u) (P.pull u)

end PCF.Flow
