module

public import Kahler.Energy.CscKMinimum
public import Kahler.LocalWedgeScalar
public import Kahler.LocalPerturbedVolume

/-! # Transfer of the smooth cscK minimum

Changing the atlas commutes with the rescaling of ddᶜ. In particular the
two sides of the quoted inequality use the same origin and the same
unnormalized energies in the Berman–Berndtsson convention.
-/
@[expose] public section
namespace Kahler.ComplexCover.Form
open Set MeasureTheory

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {G : a.Form} {d : ℝ} {f : M → ℝ}

theorem smoothPotential.unscale (hf : G.smoothPotential d f) :
    G.smoothPotential 1 (d⁻¹ • f) := by
  rw [smoothPotential_charts_iff,inv_one,one_smul]
  exact ⟨fun i => contDiffOn_const.mul (hf.charts i),(smoothPotential_charts_iff.mp hf).2⟩

namespace LocallyKahler
variable [CompactSpace M] (h : G.LocallyKahler)
local notation "B" => Form.metric h.potential

theorem wedgeConstantScalar_iff (hf : G.smoothPotential d f) :
    (B).wedgeConstantScalar d f ↔ G.wedgeConstantScalar d f := by
  rw [wedgeConstantScalar,wedgeConstantScalar,h.wedgeScalar_eq hf.unscale]

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M]

theorem wedgeAverage_eq (hf : G.smoothPotential 1 f) (d : ℝ) :
    (B).wedgeAverage d f = G.wedgeAverage d f := by
  rw [wedgeAverage,wedgeAverage,h.wedgeScalar_eq hf,h.perturbedVolume_eq hf]

theorem wedgeEnergy_eq (hf : G.smoothPotential d f) :
    (B).wedgeEnergy d f = G.wedgeEnergy d f := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  have pos := h.smoothPotential_segment hf.unscale ht
  dsimp only
  rw [smul_comm d⁻¹ t,h.wedgeAverage_eq h.smoothPotential_zero,
    h.wedgeScalar_eq pos,h.perturbedVolume_eq pos]

omit [BorelSpace M] in
/-- The external inequality on the original form supplies the exact
instance needed on the atlas of local primitives. -/
theorem bermanMinimum (ref : G.BermanMinimum) : (B).BermanMinimum := by
  intro _ conn sep _ _ _ hn _ d f g hf hg cs
  let := a.realAtlas
  have sf := h.smoothPotential_iff.mp hf
  have sg := h.smoothPotential_iff.mp hg
  rw [h.wedgeEnergy_eq sf,h.wedgeEnergy_eq sg]
  exact ref inferInstance conn sep inferInstance inferInstance a.complexAtlas_smooth hn
    h.isKahler f g sf sg ((h.wedgeConstantScalar_iff sf).mp cs)

end LocallyKahler
end Kahler.ComplexCover.Form
