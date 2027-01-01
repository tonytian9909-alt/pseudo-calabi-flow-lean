module

public import Kahler.PathDistance.LocalMabuchiMetric

/-! # Separation for the smooth Mabuchi distances

The only external comparison concerns L¹ lengths on the unit-volume
rescaling of the original form. Neither a minimizing path nor a
normalization of the endpoints is needed.
-/
@[expose] public section
namespace Kahler.ComplexCover.Form
open MeasureTheory

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace M]

/-- Nonnegativity comes from the positive radii in the Luxemburg norm. -/
theorem distanceL1_nonneg [TopologicalSpace M] {a : ComplexCover ι κ M}
    (G : a.Form) (f g : M → ℝ) : 0 ≤ G.distanceL1 f g := by
  apply Real.sInf_nonneg
  rintro _ ⟨φ,_,_,_,rfl⟩
  apply intervalIntegral.integral_nonneg zero_le_one
  intro t _
  exact Real.sInf_nonneg fun _ hr => hr.1.le

namespace LocallyKahler
variable [Fintype κ] [MetricSpace M] [CompactSpace M] [ConnectedSpace M] [BorelSpace M]
  {a : ComplexCover ι κ M} {G : a.Form} (h : G.LocallyKahler)
  (hn : 0 < Fintype.card ι) (ref : G.unitWedge.DarvasPathBound) {f g : M → ℝ}
local notation "μ" => (MeasureTheory.volume : Measure (ι → ℂ))

include h hn ref

theorem eq_of_distanceL1_eq_zero (hf : G.smoothPotential 1 f) (hg : G.smoothPotential 1 g)
    (zero : G.distanceL1 f g = 0) : f = g := by
  have cmp := DarvasComparison.of_unitWedge h.smooth
    (darvasPathBound_iff_unit.mp (h.darvasPathBound ref))
  apply (cmp.lower μ hn h.smooth).separates
    (smoothPotential_one_iff.mp (h.smoothPotential_iff.mpr hf))
    (smoothPotential_one_iff.mp (h.smoothPotential_iff.mpr hg))
  rw [← h.potential.distanceL1_eq_smoothDistance μ,h.distanceL1_eq,zero]

theorem eq_of_distanceL2_eq_zero (hf : G.smoothPotential 1 f) (hg : G.smoothPotential 1 g)
    (zero : G.distanceL2 f g = 0) : f = g :=
  h.eq_of_distanceL1_eq_zero hn ref hf hg
    (le_antisymm ((h.distanceL1_le_distanceL2 hf hg).trans_eq zero) (G.distanceL1_nonneg f g))

/-- The unnormalized distance also separates, since the background
volume is positive before it is rescaled. -/
theorem eq_of_distanceTopL2_eq_zero (hf : G.smoothPotential 1 f) (hg : G.smoothPotential 1 g)
    (zero : G.distanceTopL2 f g = 0) : f = g := by
  rw [h.distanceTopL2_eq_sqrt_mul,h.topMass_eq] at zero
  exact h.eq_of_distanceL2_eq_zero hn ref hf hg
    ((mul_eq_zero.mp zero).resolve_left (Real.sqrt_pos.mpr h.potential.topMass_pos).ne')

end LocallyKahler
end Kahler.ComplexCover.Form
