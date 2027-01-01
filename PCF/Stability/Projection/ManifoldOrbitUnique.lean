module

public import PCF.Stability.Projection.ManifoldOrbitEstimates
public import Kahler.PathDistance.MabuchiNearest

/-! # Uniqueness and the projection radius in Chen–Zheng §7

The additional geodesic comparisons are used here only. They do not
enter either the projection existence theorem or the flow estimates.
-/
@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory
open scoped Manifold ContDiff

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] {n : ℕ}
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ X]
  {g : HermitianField (Fin n) X}

local notation "G" => g.toForm

/-- A unique nearest normalized potential in Chen–Zheng's volume
convention. The automorphism realizing it need not be unique. -/
theorem manifold_unique_projection (K : g.IsKahler) (hn : 0 < n) (crit : g.fullForm.ConstantScalar) :
    let h := K.toForm.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    GlobalReferences b h.smooth → (G).unitWedge.DarvasPathBound → (G).BermanUniqueness →
    (G).GeodesicReferences → ∀ φ ∈ (G).energySlice,
      ∃! ρ, ρ ∈ (G).orbitSlice 0 ∧ ∀ y ∈ (G).orbitSlice 0,
        (G).halfScaledDistance φ ρ ≤ (G).halfScaledDistance φ y := by
  intro h b
  let := b.chartMetric
  intro ref distance rigid geo φ hφ
  simp only [h.halfScaledDistance_le_iff_distanceL2]
  exact h.existsUnique_nearest_cscK (by simpa using hn) (K.constantScalar_iff.mp crit) geo
    hφ distance (manifold_orbit_compact K hn crit ref distance rigid)

/-- For every minimizer, the squared gap controls the squared distance.
Taking the zero competitor improves the radius in (7.6) from 2ε to ε.
The statement requires no orbit compactness or Darvas lower bound. -/
theorem manifold_projection_gap (K : g.IsKahler) (hn : 0 < n)
    (crit : g.fullForm.ConstantScalar) {φ ρ : X → ℝ} (hφ : φ ∈ (G).energySlice)
    (mem : ρ ∈ (G).orbitSlice 0)
    (near : ∀ y ∈ (G).orbitSlice 0, (G).halfScaledDistance φ ρ ≤ (G).halfScaledDistance φ y) :
    let h := K.toForm.locallyKahler
    letI := h.potential.chartMetric
    (G).GeodesicReferences →
    (∀ y ∈ (G).orbitSlice 0, (G).halfScaledDistance φ ρ ^ 2 +
      (G).halfScaledDistance ρ y ^ 2 ≤ (G).halfScaledDistance φ y ^ 2) ∧
    ∀ ε : ℝ, (∀ x, |φ x| ≤ ε) →
      (G).halfScaledDistance 0 ρ ≤ Real.sqrt ((1/2 : ℝ)^n * (G).topMass) * ε := by
  intro h
  let := h.potential.chartMetric
  intro geo
  have dim : 0 < Fintype.card (Fin n) := by simpa using hn
  have scalar := K.constantScalar_iff.mp crit
  refine ⟨fun _ hy => h.orbit_pythagorean_halfScaled dim scalar geo hφ mem near hy,?_⟩
  intro ε cap
  have zero := h.zero_mem_energySlice
  have d := h.distanceL2_pseudoMetricOn
  have cmp := h.orbit_pythagorean dim scalar geo hφ mem
    (fun x hx => (h.halfScaledDistance_le_iff_distanceL2 _ _ _ _).mp (near x hx))
    (h.self_mem_orbitSlice zero)
  have radius := (sq_le_sq₀ (d.nonneg mem.1 zero) (d.nonneg hφ zero)).mp
    ((le_add_of_nonneg_left (sq_nonneg _)).trans cmp)
  rw [d.symm hφ zero] at radius
  rw [h.halfScaledDistance_eq_distanceL2,Fintype.card_fin,d.symm zero mem.1]
  exact mul_le_mul_of_nonneg_left
    (radius.trans (h.distanceL2_le zero hφ (fun x => by simpa using cap x))) (Real.sqrt_nonneg _)

end PCF.Flow
