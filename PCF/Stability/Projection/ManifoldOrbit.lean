module

public import PCF.Stability.Projection.OriginalOrbitCompact
public import Kahler.EnergyOrigin
public import Kahler.FullScalar
public import Kahler.ClosedManifold

/-! # Nearest normalized cscK potentials on a compact Kähler manifold

Chen–Zheng §7. The metric used for the minimization is the smooth
Mabuchi path distance. We keep the volume conversion in the conclusion.
Neither the construction of a global trajectory nor properness of the
Mabuchi energy is an input.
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

/-- One cover at each d₁ radius, chosen independently of the potential
to be projected. -/
theorem manifold_orbit_compact (K : g.IsKahler) (hn : 0 < n) (crit : g.fullForm.ConstantScalar) :
    let h := K.toForm.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    GlobalReferences b h.smooth → (G).unitWedge.DarvasPathBound → (G).BermanUniqueness →
      (G).CompactOrbitBalls 0 := by
  intro h b
  let := b.chartMetric
  intro ref
  exact compact_orbit_of_form h hn (K.constantScalar_iff.mp crit) ref b.chartMetric_background

/-- Equation (7.6) with existence. The same representative minimizes
both normalizations. There is no smallness restriction on ε here. -/
theorem manifold_orbit_projection (K : g.IsKahler) (hn : 0 < n) (crit : g.fullForm.ConstantScalar) :
    let h := K.toForm.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    GlobalReferences b h.smooth → (G).unitWedge.DarvasPathBound → (G).BermanUniqueness →
    ∀ φ ∈ (G).energySlice, ∀ ε : ℝ, (∀ x, |φ x| ≤ ε) →
      ∃ ρ ∈ (G).orbitSlice 0, (∀ x ∈ (G).orbitSlice 0, (G).distanceL2 φ ρ ≤ (G).distanceL2 φ x) ∧
        (∀ x ∈ (G).orbitSlice 0, (G).distanceTopL2 φ ρ ≤ (G).distanceTopL2 φ x) ∧
        (G).distanceL2 0 ρ ≤ 2 * ε ∧ (G).distanceTopL2 0 ρ ≤ Real.sqrt (G).topMass * (2 * ε) := by
  intro h b
  let := b.chartMetric
  intro ref distance rigid φ hφ ε bound
  exact h.exists_nearest_of_compact_orbit_balls_le h.zero_mem_energySlice hφ
    (manifold_orbit_compact K hn crit ref distance rigid) (fun x => by simpa using bound x)

end PCF.Flow
