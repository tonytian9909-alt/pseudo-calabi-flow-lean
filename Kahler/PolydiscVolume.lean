module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Kahler.RealModel

/-! # Scaling closed polydiscs in complex coordinate space

The norm on Fin m → ℂ is the sup norm. Translation leaves volume
unchanged, and dilation by t scales it by t^(2m). The normalizing
constant is kept explicit so it can cancel against density bounds.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory Metric

def polydiscVolume (m : ℕ) : ℝ :=
  volume.real (closedBall (0 : Fin m → ℂ) 1)

theorem polydiscVolume_finite (m : ℕ) : volume (closedBall (0 : Fin m → ℂ) 1) < ⊤ :=
  measure_closedBall_lt_top

theorem polydiscVolume_pos (m : ℕ) : 0 < polydiscVolume m :=
  ENNReal.toReal_pos (measure_closedBall_pos volume _ zero_lt_one).ne'
    (polydiscVolume_finite m).ne

variable {m : ℕ} {s t : ℝ}

theorem volume_closedPolydisc (q : Fin m → ℂ) (ht : 0 < t) :
    volume.real (closedBall q t) = polydiscVolume m * t ^ (2 * m) := by
  rw [Measure.addHaar_real_closedBall' volume q ht.le,
    ComplexCover.real_model_dimension,Fintype.card_fin,mul_comm]
  rfl

theorem volume_closedPolydisc_ratio (p q : Fin m → ℂ) (hs : 0 < s) (ht : 0 < t) :
    volume.real (closedBall p s) / volume.real (closedBall q t) = (s / t) ^ (2 * m) := by
  rw [volume_closedPolydisc p hs,volume_closedPolydisc q ht,div_pow,
    mul_div_mul_left _ _ (polydiscVolume_pos m).ne']

/-- Cancellation against an mth power of a density denominator at scale t². -/
theorem volume_closedPolydisc_div_pow (q : Fin m → ℂ) (ht : 0 < t) (D : ℝ) :
    volume.real (closedBall q t) / (D * t ^ 2) ^ m = polydiscVolume m / D ^ m := by
  rw [volume_closedPolydisc q ht,mul_pow,pow_mul,
    mul_div_mul_right _ _ (pow_pos (pow_pos ht 2) m).ne']

end Kahler
