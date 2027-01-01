module

public import Kahler.Energy.CscK
public import Kahler.Energy.CoverAubinDensity
public import Kahler.MetricShift

/-! # Invariance of constant scalar curvature under additive shifts -/
@[expose] public section
namespace Kahler.ComplexCover.Potential

theorem ConstantScalar.shift {I κ X : Type*} [Fintype I] [DecidableEq I] [MetricSpace X]
    {a : ComplexCover I κ X} {u : a.Potential} (h : u.ConstantScalar) (d : ℝ) :
    (u.shift d).ConstantScalar := by
  obtain ⟨R,hR⟩ := h
  exact ⟨R,fun x => (u.shift_scalarCurvature d x).trans (hR x)⟩

end Kahler.ComplexCover.Potential
