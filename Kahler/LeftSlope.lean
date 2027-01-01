module

public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # The sign of a time derivative at a minimum on a closed interval -/
@[expose] public section
namespace Kahler.ComplexCover
open Filter Set
open scoped Topology

/-- At any minimum after the initial time, left slopes are nonpositive. -/
theorem time_nonpos_of_min {s T t d : ℝ} {g : ℝ → ℝ} (ht : t ∈ Ioc s T)
    (hd : HasDerivWithinAt g d (Icc s T) t) (hm : ∀ r ∈ Icc s T, g t ≤ g r) : d ≤ 0 := by
  have left := hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsLT_of_mem ht)
  apply le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp left)
  filter_upwards [Icc_mem_nhdsLT_of_mem ht, self_mem_nhdsWithin] with r hr hrt
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hm r hr)) (sub_nonpos.mpr hrt.le)

end Kahler.ComplexCover
