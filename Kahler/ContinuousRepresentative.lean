module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.IsLUB

/-! # Continuous representatives from almost everywhere uniform approximation

Each error bound may have its own exceptional set. Full support extends
the comparison of two continuous approximants to every point. Only a
countable sequence of errors is needed to recover the original function.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Filter Topology

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [MetricSpace Y]
  {μ : Measure X} [μ.IsOpenPosMeasure] {ε : ℝ}

theorem dist_le_of_ae {g v : C(X, Y)} (h : ∀ᵐ x ∂μ, dist (g x) (v x) ≤ ε) (x : X) :
    dist (g x) (v x) ≤ ε :=
  closure_minimal (Set.Subset.refl _) (isClosed_le (g.continuous.dist v.continuous)
    continuous_const) (Measure.dense_of_ae h x)

theorem abs_sub_le_of_ae {g v : C(X, ℝ)} (h : ∀ᵐ x ∂μ, |g x - v x| ≤ ε) (x : X) :
    |g x - v x| ≤ ε := by
  simp only [← Real.dist_eq] at h ⊢
  exact dist_le_of_ae h x

variable [CompactSpace X] (μ)

theorem exists_continuous_representative_of_dist [CompleteSpace Y] {u : X → Y}
    (approx : ∀ ε : ℝ, 0 < ε → ∃ v : C(X, Y), ∀ᵐ x ∂μ, dist (u x) (v x) ≤ ε) :
    ∃ g : C(X, Y), u =ᵐ[μ] g := by
  obtain ⟨r, anti, pos, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose v hv using fun n => approx (r n) (pos n)
  have cauchy : CauchySeq v := by
    refine cauchySeq_of_le_tendsto_0' (fun n => r n + r n) ?_ (by simpa using lim.add lim)
    intro n m hnm
    refine (ContinuousMap.dist_le (add_nonneg (pos n).le (pos n).le)).mpr ?_
    apply dist_le_of_ae (μ := μ)
    filter_upwards [hv n, hv m] with x hn hm
    exact (dist_triangle_left _ _ (u x)).trans (add_le_add hn (hm.trans (anti.antitone hnm)))
  obtain ⟨g, conv⟩ := cauchySeq_tendsto_of_complete cauchy
  refine ⟨g, ?_⟩
  filter_upwards [ae_all_iff.mpr hv] with x hx
  have point := (ContinuousMap.tendsto_iff_tendstoUniformly.mp conv).tendsto_at x
  exact dist_le_zero.mp (le_of_tendsto_of_tendsto' (tendsto_const_nhds.dist point) lim hx)

theorem exists_continuous_representative {u : X → ℝ}
    (approx : ∀ ε : ℝ, 0 < ε → ∃ v : C(X, ℝ), ∀ᵐ x ∂μ, |u x - v x| ≤ ε) :
    ∃ g : C(X, ℝ), u =ᵐ[μ] g := by
  apply exists_continuous_representative_of_dist μ
  simpa only [Real.dist_eq] using approx

end Kahler
