module

public import Kahler.TimeWeight
import Mathlib.Tactic.Positivity

/-! # Time weights without initial regularity

Translate the zero of the time weight into the open interval, then
pass to the endpoint in the weight at a fixed observation time.
No limit of the moment itself at the endpoint is needed.
-/
@[expose] public section
noncomputable section
namespace Kahler.TimeWeight
open Set Filter
open scoped Topology

/-- Pass to the limit in a bound uniform in the starting time. -/
theorem weight_of_later_starts {s t p Y B : ℝ} (ht : s < t) (hp : 0 ≤ p)
    (h : ∀ r ∈ Ioo s t, (t-r)^p * Y ≤ B) : (t-s)^p * Y ≤ B := by
  have hc : Continuous (fun r : ℝ => (t-r)^p * Y) :=
    ((Real.continuous_rpow_const hp).comp (continuous_const.sub continuous_id)).mul
      continuous_const
  have hl : Tendsto (fun r : ℝ => (t-r)^p * Y) (𝓝[>] s) (𝓝 ((t-s)^p * Y)) :=
    hc.continuousWithinAt
  apply le_of_tendsto hl
  filter_upwards [Ioo_mem_nhdsGT ht] with r hr using h r hr

/-- Riccati estimate on (0,T) with exactly the slope constant for [0,T).
In particular the moment can diverge at time zero. -/
theorem time_weight_open {p k C T : ℝ} {y : ℝ → ℝ} (hp : 0 < p) (hk : 0 < k) (hC : 0 ≤ C)
    (hc : ContinuousOn y (Ioo 0 T)) (hy : ∀ t ∈ Ioo 0 T, 0 ≤ y t)
    (hd : ∀ t ∈ Ioo 0 T, ∃ d, HasDerivAt y d t ∧ d ≤ -k * y t ^ (1 + p⁻¹) + C)
    (t : ℝ) (ht : t ∈ Ioo 0 T) : t ^ p * y t ≤ slopeBound p k C T := by
  suffices (t-0)^p * y t ≤ slopeBound p k C T by simpa only [sub_zero] using this
  refine weight_of_later_starts ht.1 hp.le (fun s hs => ?_)
  have c : ContinuousOn y (Ico s T) := hc.mono fun _ h => ⟨hs.1.trans_le h.1, h.2⟩
  have h : (t-s)^(p+1) * y t ≤ slopeBound p k C T * (t-s) := by
    refine integrate_linear (by positivity : 0 < p+1) c ?_ t ⟨hs.2, ht.2⟩
    intro r hr
    have hr₀ : r ∈ Ioo 0 T := ⟨hs.1.trans hr.1, hr.2⟩
    have he : r-s ∈ Ioo 0 T := ⟨sub_pos.mpr hr.1, (sub_lt_self r hs.1).trans hr.2⟩
    obtain ⟨d, dd, bound⟩ := hd r hr₀
    refine ⟨d, dd, ?_⟩
    simpa only [add_sub_cancel_right] using weighted_slope hp hk hC he (hy r hr₀) bound
  have hs' := sub_pos.mpr hs.2
  rw [Real.rpow_add_one hs'.ne', mul_right_comm] at h
  exact le_of_mul_le_mul_right h hs'

end Kahler.TimeWeight
