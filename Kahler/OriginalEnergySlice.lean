module

public import Kahler.LocalFormEnergy
import Kahler.ChartMetric
import Kahler.NormalizedMetric

/-! # Uniqueness of the normalized potential on the original cover -/
@[expose] public section
namespace Kahler.ComplexCover.Form.LocallyKahler
open MeasureTheory Set

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [TopologicalSpace M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : ComplexCover ι κ M} {G : a.Form} (h : G.LocallyKahler) {f g : M → ℝ}
local notation "B" => Form.metric h.potential

variable [T2Space M] [ConnectedSpace M]

include h in
/-- At equal Aubin–Mabuchi energy, equality of the two perturbed
forms on the original domains implies equality of the functions. -/
theorem eq_of_testForm_eq (hf : G.smoothPotential 1 f) (hg : G.smoothPotential 1 g)
    (same : ∀ i y, y ∈ (a.e i).source →
      a.testForm G.coeff f i y = a.testForm G.coeff g i y)
    (energy : G.aubinEnergy f = G.aubinEnergy g) : f = g := by
  let := h.potential.chartMetric
  let ν := (volume : Measure (ι → ℂ))
  obtain ⟨_,u,p⟩ := Form.smoothPotential_one_iff.mp (h.smoothPotential_iff.mpr hf)
  obtain ⟨_,v,q⟩ := Form.smoothPotential_one_iff.mp (h.smoothPotential_iff.mpr hg)
  apply p.eq_of_metric_eq_of_aubinMabuchi_eq ν q
  · intro i y hy
    rw [h.represented_metric p hy,h.represented_metric q hy]
    exact same _ _ (h.mem hy)
  · rw [← p.aubinEnergy_eq ν,← q.aubinEnergy_eq ν,h.aubinEnergy_eq hf,h.aubinEnergy_eq hg]
    exact energy

end Kahler.ComplexCover.Form.LocallyKahler
