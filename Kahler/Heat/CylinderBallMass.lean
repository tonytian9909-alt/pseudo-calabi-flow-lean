module

public import Kahler.BallAverage
public import Kahler.Heat.CylinderGeometry
public import Kahler.Heat.CylinderVolumeUnique
public import Kahler.ChartLinked
import Kahler.VolumeSupport

/-! # The denominator in the mean value estimate on a cylinder

Both assertions use the same density as the Riemannian integral. In
particular finite total volume on the noncompact product is unnecessary.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set MeasureTheory Manifold
open scoped Manifold ENNReal

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [CompactSpace X]
  [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] [Countable κ]
  {a : ComplexCover ι κ X} {k : a.Potential} {l u v : ℝ}
local notation "J" => 𝓘(ℝ, ι → ℂ)
local notation "C" => (ModelWithCorners.prod J (𝓡∂ 1))

theorem productUnitBall_volume_pos (k : a.Potential) (hl : 0 < l) (y : X) :
    0 < (k.productVolume l).real (productUnitBall (fun x => l * k.chartDistance y x)) := by
  let d x := l * k.chartDistance y x
  have cd : Continuous d := continuous_const.mul (k.continuous_chartDistance k.linked y)
  have zero : d y = 0 := by
    change l * Chain.distance k.step y y = 0
    rw [Chain.diag,mul_zero]
  let c := ENNReal.ofReal (l ^ (2 * Fintype.card ι))
  let := k.riemannianVolume_open_pos
  let := k.riemannianVolume_finite
  let := k.riemannianVolume.smul_finite (show c ≠ ⊤ from ENNReal.ofReal_ne_top)
  have op : (c • k.riemannianVolume).IsOpenPosMeasure :=
    Measure.isOpenPosMeasure_smul _ (ENNReal.ofReal_pos.mpr (pow_pos hl _)).ne'
  exact (productUnitBall_mass (μ := c • k.riemannianVolume) cd zero).1

/-- The chart densities and null faces suffice. Replacing the volume by
a measure with the same properties cannot alter the denominator. -/
theorem IsCylinderVolume.ball_mass [Fact (u < v)] {hl : 0 < l}
    {μ : Measure (X × Icc u v)} (vol : k.IsCylinderVolume u v hl μ)
    {B : Set (X × Icc u v)} {y : X}
    (image : Cylinder.inclusion '' B = productUnitBall (fun x => l * k.chartDistance y x)) :
    letI := a.realAtlas
    μ ((C).boundary (X × Icc u v)) = 0 → 0 < μ.real B := by
  let := a.realAtlas
  intro edge
  have eq := vol.unique ((k.productVolume_isProductVolume hl).cylinder u v)
    edge (Cylinder.boundary_null J _)
  rw [eq, measureReal_def, Cylinder.measurableEmbedding.comap_apply, image]
  exact k.productUnitBall_volume_pos hl y

end Kahler.ComplexCover.Potential
