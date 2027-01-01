module

public import Kahler.Dbar.SingularMetricEstimate

/-! # Weighted coordinate estimate for an integrable singular potential

The energy and the weak equation are both expressed in the caller's
chart volume. The curvature current is tested using Euclidean volume.
-/
@[expose] public section
namespace Kahler
open MeasureTheory ComplexHessian ComplexCoordinates
open PotentialChart (complexify)
open scoped ContDiff ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The factor relating geometric and determinant volume is removed
before changing Haar normalization. Neither operation changes δ. -/
theorem Demailly.chart (solve : Demailly ι) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (hn : 0 < Fintype.card ι) {U : Set (ι → ℂ)} (dom : WeaklyPseudoconvex U)
    {P Ψ : (ι → ℂ) → ℝ} (sm : ContDiffOn ℝ ∞ P U)
    (pos : ∀ z ∈ U, (gram X Y (complexify P) z).PosDef)
    {δ : ℝ} (hd : 0 < δ)
    (curv : PositiveLeviCurrent volume U (fun z => Ψ z - δ * P z)) :
    DbarBound ν (hermitianVolume ν U (gram X Y (complexify P))) U P Ψ δ := by
  have bound := solve.solve_current hn dom sm pos hd curv
  have mass := fundamentalVolume_eq (ν := volume)
    ((ae_restrict_mem dom.isOpen.measurableSet).mono fun y hy => (pos y hy).posSemidef)
  exact (bound.of_volume_smul (by positivity) ENNReal.ofReal_ne_top mass).changeHaar ν

end Kahler
