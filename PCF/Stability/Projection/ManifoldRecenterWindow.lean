module

public import PCF.Stability.Projection.RecenterWindow
public import PCF.Stability.Projection.ManifoldRecenter
import Mathlib.Tactic.NormNum

/-! # Chen–Zheng Lemma 7.7 on the original Kähler manifold

One low-energy threshold works for every normalized solution on a
window with the prescribed density bound, independently of its start
time. The same lift preserves the energy and gives the small norm.
-/
@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory Kahler.Spatial PCF.Flow.ParabolicTheory
open scoped Manifold ContDiff

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] {n : ℕ}
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ X]
  {g : HermitianField (Fin n) X}

local notation "G" => g.toForm

local notation "A" => ComplexCover.of_manifold (Fin n) X

/-- Take k = 2 for the stability application. The window begins at s and
the target time belongs to [s+τ,s+2τ). No global trajectory is assumed. -/
theorem manifold_recenter_window (B : g.IsKahler) (hn : 0 < n)
    (crit : g.fullForm.ConstantScalar) :
    let h := B.toForm.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    ∀ ref : GlobalReferences b h.smooth, FormLimitReferences (G) →
    let d := ref.data hn b.chartMetric_background volume (by norm_num) (by norm_num)
      (GlobalReferences.exponents hn).1 (GlobalReferences.gap hn)
    let m := d.cover.model
    ∀ L : ℝ, 0 ≤ L → ∀ τ : ℝ, 0 < τ → ∀ k : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧
    ∀ x ∈ interiorStates m {u | ∀ p, |m.F u p| ≤ L} τ, (G).kEnergy x.val ≤ δ →
      ∃ ρ ∈ (G).orbitSlice 0, ∃ σ : (A).Aut₀,
        (G).pullsPerturbation ρ 0 σ.val.val.toContinuousMap ∧
        (∀ y ∈ (G).orbitSlice 0, (G).halfScaledDistance x.val ρ ≤ (G).halfScaledDistance x.val y) ∧
        let w := (x.val - ρ) ∘ (fun p => σ⁻¹ • p)
        w ∈ (G).energySlice ∧ (G).kEnergy w = (G).kEnergy x.val ∧
          ∀ α : ℝ, 0 ≤ α → α ≤ 1 → ∀ i, Bound α (Metric.ball 0 1) ε k
            (h.atlas.ballRefinement.localScalar w i) := by
  intro h b
  let := b.chartMetric
  intro ref extra d m L hL τ ht k ε pos
  let U := {u | ∀ p, |m.F u p| ≤ L}
  have bound : m.FBound U := ⟨L,hL,fun _ hu => hu⟩
  obtain ⟨δ,hδ,small⟩ := recenter_window h hn (B.constantScalar_iff.mp crit) ref
    b.chartMetric_background extra U bound τ ht k ε pos
  have cover := manifold_orbit_compact B hn crit ref extra.distance extra.rigidity
  refine ⟨δ,hδ,fun x hx low => ?_⟩
  have state := (original_window_state h x).1
  obtain ⟨ρ,mem,near,_⟩ := h.exists_nearest_of_compact_orbit_balls h.zero_mem_energySlice state cover
  obtain ⟨σ,hs,pull⟩ := mem.2
  rw [← (A).aut₀_biholomorphic] at hs
  obtain ⟨g,rfl⟩ := hs
  have best (y) (hy : y ∈ (G).orbitSlice 0) :=
    (h.halfScaledDistance_le_iff_distanceL2 x.val ρ x.val y).mpr (near y hy)
  obtain ⟨slice,eq⟩ := manifold_recenter B hn crit extra.minimum state mem.1 g pull
  exact ⟨ρ,mem,g,pull,best,slice,eq,small x hx low ρ mem best g pull⟩

end PCF.Flow
