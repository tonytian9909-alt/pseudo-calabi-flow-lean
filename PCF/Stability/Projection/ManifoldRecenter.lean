module

public import Kahler.Energy.MabuchiOrbitEnergy
public import Kahler.FullScalar
public import Kahler.ClosedManifold
import Kahler.ChartMetric

/-! # Chen–Zheng Lemma 7.6 for the original Hermitian field

The same choice of lift as in Lemma 7.5 can be used. Its inverse acts
on the difference of potentials, with no additional constant.
-/
@[expose] public section
namespace PCF.Flow
open Kahler
open scoped Manifold ContDiff

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] {n : ℕ}
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ X]
  {g : HermitianField (Fin n) X}

local notation "G" => g.toForm

local notation "A" => ComplexCover.of_manifold (Fin n) X

/-- This assertion holds for every lift, even outside a bounded orbit ball. -/
theorem manifold_recenter (K : g.IsKahler) (hn : 0 < n) (crit : g.fullForm.ConstantScalar)
    (minimum : (G).BermanMinimum) {φ ρ : X → ℝ}
    (hφ : φ ∈ (G).energySlice) (hρ : ρ ∈ (G).energySlice)
    (σ : (A).Aut₀) (pull : (G).pullsPerturbation ρ 0 σ.val.val.toContinuousMap) :
    let w := (φ - ρ) ∘ (fun x => σ⁻¹ • x)
    w ∈ (G).energySlice ∧ (G).kEnergy w = (G).kEnergy φ := by
  let h := K.toForm.locallyKahler
  let := h.potential.chartMetric
  exact h.recenter_of_cscK (by simpa using hn) (K.constantScalar_iff.mp crit) minimum hφ hρ σ pull

end PCF.Flow
