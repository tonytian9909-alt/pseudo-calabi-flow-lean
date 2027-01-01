module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue

/-! # Integrating a one-sided speed bound -/
@[expose] public section
namespace Kahler
open Set Filter
open scoped Topology

/-- A continuous scalar function whose upper right slopes are bounded by g
can increase by at most the integral of g. No derivative of f is required. -/
theorem sub_le_integral_of_right_slope {a b : ℝ} {f g : ℝ → ℝ}
    (hab : a ≤ b) (cf : ContinuousOn f (Icc a b)) (cg : ContinuousOn g (Icc a b))
    (bound : ∀ s ∈ Ico a b, ∀ L : ℝ, g s < L →
      ∀ᶠ t in 𝓝[>] s, f t - f s ≤ (t-s) * L) :
    f b - f a ≤ ∫ t in a..b, g t := by
  let B (s : ℝ) := f a + ∫ t in a..s, g t
  have d (s) (hs : s ∈ Icc a b) : HasDerivWithinAt B (g s) (Icc a b) s := by
    have := Fact.mk hs
    exact (intervalIntegral.integral_hasDerivWithinAt_right
      ((cg.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1)
      (cg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s) (cg s hs)).const_add (f a)
  refine sub_le_iff_le_add'.mpr (image_le_of_liminf_slope_right_le_deriv_boundary
    (B := B) (B' := g) cf (by simp [B]) (fun s hs => (d s hs).continuousWithinAt)
    ?_ ?_ (right_mem_Icc.mpr hab))
  · intro s hs
    exact (d s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc hs.1 le_rfl))
  · intro s hs r hr
    obtain ⟨L, hL, lt⟩ := exists_between hr
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin, bound s hs L hL] with t ht le
    rw [slope_def_field]
    exact ((div_le_iff₀' (sub_pos.mpr ht)).mpr le).trans_lt lt

end Kahler
