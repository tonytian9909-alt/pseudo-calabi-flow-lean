module

public import Kahler.FormSlice
public import Kahler.LocalPerturbedScalar
public import Kahler.LocalPerturbedVolume

/-! # Aubin–Mabuchi and K-energy on the original form

All identities concern the same scalar function. The segment stays
positive on the closed unit interval. The denominators of both normalized
energies are computed from the background, even at the other endpoint.
-/
@[expose] public section
namespace Kahler.ComplexCover.Form.LocallyKahler
open MeasureTheory Set

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [TopologicalSpace M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : ComplexCover ι κ M} {G : a.Form} (h : G.LocallyKahler) {f g : M → ℝ}
local notation "B" => Form.metric h.potential

theorem meanAt_eq (hf : G.smoothPotential 1 f) (v : M → ℝ) :
    (B).meanAt f v = G.meanAt f v := by
  rw [meanAt,meanAt,h.perturbedVolume_eq hf,h.perturbedVolume_eq h.smoothPotential_zero]

theorem aubinEnergy_eq (hf : G.smoothPotential 1 f) :
    (B).aubinEnergy f = G.aubinEnergy f := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  exact fun _ ht => h.meanAt_eq (h.smoothPotential_segment hf ht) f

theorem energySlice_eq : (B).energySlice = G.energySlice := by
  ext v
  change ((B).smoothPotential 1 v ∧ (B).aubinEnergy v = 0) ↔
    G.smoothPotential 1 v ∧ G.aubinEnergy v = 0
  rw [h.smoothPotential_iff]
  exact and_congr_right fun hv => by rw [h.aubinEnergy_eq hv]

theorem scalarAverage_eq (hf : G.smoothPotential 1 f) :
    (B).scalarAverage f = G.scalarAverage f := by
  rw [scalarAverage,scalarAverage,h.scalarAt_eq hf,h.perturbedVolume_eq hf]

/-- The two endpoints may be arbitrary smooth potentials in the same class. -/
theorem segmentEnergy_eq (hf : G.smoothPotential 1 f) (hg : G.smoothPotential 1 g) :
    (B).segmentEnergy 1 f g = G.segmentEnergy 1 f g := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  have pos := h.smoothPotential_between hf hg ht
  simp only [inv_one,one_smul,h.scalarAverage_eq hf,h.scalarAt_eq pos,h.perturbedVolume_eq pos]

theorem kEnergy_eq (hf : G.smoothPotential 1 f) : (B).kEnergy f = G.kEnergy f := by
  rw [kEnergy,kEnergy,h.segmentEnergy_eq h.smoothPotential_zero hf,
    h.perturbedVolume_eq h.smoothPotential_zero]

end Kahler.ComplexCover.Form.LocallyKahler
