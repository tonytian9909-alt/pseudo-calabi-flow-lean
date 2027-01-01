module

public import Kahler.Mollify

/-! # Local uniform approximation by convolution

A compact neighborhood is fixed before the tolerance. The indicator
cutoff on a larger compact set agrees with the original function on
every closed kernel ball used in that neighborhood.
-/
@[expose] public section
namespace Kahler.Mollify
open MeasureTheory Set Metric
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The convolution data are exposed so local properties of the function
can be transferred using only the values inside the kernel balls. -/
theorem local_approximation (ν : Measure E) [ν.IsAddHaarMeasure]
    {u : E → ℝ} {U K : Set E} (cont : ContinuousOn u U) (op : IsOpen U)
    (ck : IsCompact K) (sub : K ⊆ U) :
    ∃ L : Set E, IsCompact L ∧ K ⊆ interior L ∧ L ⊆ U ∧
      ∀ ε : ℝ, 0 < ε → ∃ (b : ContDiffBump (0 : E)) (f : E → ℝ), Integrable f ν ∧
        (∀ x ∈ L, closedBall x b.rOut ⊆ U ∧ EqOn f u (closedBall x b.rOut)) ∧
        ContDiff ℝ ∞ (smooth ν b f) ∧ ∀ x ∈ L, |smooth ν b f x - u x| ≤ ε := by
  obtain ⟨L, cl, near, lu⟩ := exists_compact_between ck op sub
  obtain ⟨δ, hd, ru⟩ := cl.exists_cthickening_subset_open op lu
  let R := cthickening δ L
  have cr : IsCompact R := cl.cthickening
  let f := R.indicator u
  have eq : EqOn f u R := fun _ hx => indicator_of_mem hx _
  have cu := cont.mono ru
  have hf : Integrable f ν :=
    (integrable_indicator_iff cr.measurableSet).mpr (cu.integrableOn_compact cr)
  refine ⟨L, cl, near, lu, ?_⟩
  intro ε he
  obtain ⟨r, hr, bound⟩ := Metric.uniformContinuousOn_iff.mp
    (cr.uniformContinuousOn_of_continuous cu) ε he
  have small := lt_min hd hr
  let b : ContDiffBump (0 : E) := ⟨_, _, half_pos small, half_lt_self small⟩
  have room (x) (hx : x ∈ L) : closedBall x b.rOut ⊆ R :=
    (closedBall_subset_closedBall (min_le_left δ r)).trans (closedBall_subset_cthickening hx δ)
  refine ⟨b, f, hf, fun x hx => ⟨(room x hx).trans ru, eq.mono (room x hx)⟩,
    b.hasCompactSupport_normed.contDiff_convolution_left _ b.contDiff_normed hf.locallyIntegrable, ?_⟩
  intro x hx
  have xr := room x hx (mem_closedBall_self b.rOut_pos.le)
  rw [← Real.dist_eq, ← eq xr]
  refine b.dist_normed_convolution_le hf.aestronglyMeasurable fun y hy => ?_
  have yr := room x hx (ball_subset_closedBall hy)
  rw [eq yr, eq xr]
  exact (bound y yr x xr ((mem_ball.mp hy).trans_le (min_le_right δ r))).le

end Kahler.Mollify
