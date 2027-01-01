module

public import Kahler.ProductGeometry.ProductVolume

/-! # Full support of the volume given by the real Gram densities -/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set
open scoped ENNReal

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Countable κ] [TopologicalSpace X]
  [MeasurableSpace X] [BorelSpace X] {a : ComplexCover ι κ X} (k : a.Potential)

theorem riemannianVolume_open_pos : k.riemannianVolume.IsOpenPosMeasure := by
  rw [k.riemannianVolume_eq]
  let := k.volume_open_pos MeasureTheory.volume
  exact Measure.isOpenPosMeasure_smul _ (pow_ne_zero _ (by norm_num))

theorem riemannianVolume_pos_of_open [CompactSpace X] {S : Set X} (hs : IsOpen S)
    (hne : S.Nonempty) : 0 < k.riemannianVolume.real S := by
  let := k.riemannianVolume_open_pos
  let := k.riemannianVolume_finite
  exact ENNReal.toReal_pos (hs.measure_ne_zero _ hne) (measure_ne_top _ _)

end Kahler.ComplexCover.Potential
