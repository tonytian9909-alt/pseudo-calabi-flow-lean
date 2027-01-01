module

public import Kahler.Mollify
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-! # Smoothing by averaging a continuous Banach-valued orbit

Only the translated points near the centre of the chart enter the scalar
convolution. We restrict to their compact image before extending by zero.
-/
@[expose] public section
namespace Kahler.Mollify
open MeasureTheory ContinuousLinearMap Metric Set Filter
open scoped Convolution Topology ContDiff

variable {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] (μ : Measure W) [μ.IsAddHaarMeasure]
  (b : ContDiffBump (0 : W)) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {g : W → E}

theorem orbit_close (hg : Continuous g) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ p : ContDiffBump (0 : W), p.rOut ≤ r →
      dist (smooth μ p g 0) (g 0) < ε := by
  obtain ⟨r,hr,h⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := 0)) _ (half_pos he)
  refine ⟨r,hr,fun p hp => lt_of_le_of_lt ?_ (half_lt_self he)⟩
  exact p.dist_normed_convolution_le hg.aestronglyMeasurable
    (fun _ hy => (h ((mem_ball.mp hy).trans_le hp)).le)

theorem ev_orbit_average (hg : Continuous g) (ev : E →L[ℝ] ℝ) :
    ev (smooth μ b g 0) = ∫ d, b.normed μ d * ev (g (-d)) ∂μ := by
  have h := (b.hasCompactSupport_normed (μ := μ)).convolutionExists_left_of_continuous_right
    (lsmul ℝ ℝ) ((b.contDiff_normed (n := 1)).continuous.locallyIntegrable (μ := μ)) hg 0
  rw [smooth, convolution_def, ← ev.integral_comp_comm h.integrable]
  simp only [lsmul_apply, map_smul, smul_eq_mul, zero_sub]

theorem contDiffAt_orbit_average {X : Type*} [TopologicalSpace X]
    {e : OpenPartialHomeomorph W X} {x : W} {F : X → ℝ}
    (hg : Continuous g) (ev : X → E →L[ℝ] ℝ) (hF : Continuous F)
    (h : ∀ᶠ z in 𝓝 x, ∀ d ∈ closedBall (0 : W) b.rOut,
      ev (e z) (g (-d)) = F (e (z-d)) ∧ z-d ∈ e.source) :
    ContDiffAt ℝ ∞ (fun z => ev (e z) (smooth μ b g 0)) x := by
  obtain ⟨r,hr,hz⟩ := nhds_basis_closedBall.eventually_iff.mp h
  let K := (fun p : W × W => p.1 - p.2) ''
    (closedBall x r ×ˢ closedBall (0 : W) b.rOut)
  have hk : IsCompact K := ((isCompact_closedBall _ _).prod
    (isCompact_closedBall _ _)).image (continuous_fst.sub continuous_snd)
  have sub : K ⊆ e.source := by
    rintro _ ⟨⟨z,d⟩,⟨l,m⟩,rfl⟩
    exact (hz l d m).2
  have int : Integrable (K.indicator (F ∘ e)) μ :=
    (integrable_indicator_iff hk.measurableSet).mpr
      ((hF.comp_continuousOn (e.continuousOn.mono sub)).integrableOn_compact hk)
  have reg : ContDiff ℝ ∞ (smooth μ b (K.indicator (F ∘ e))) :=
    b.hasCompactSupport_normed.contDiff_convolution_left _ b.contDiff_normed int.locallyIntegrable
  apply reg.contDiffAt.congr_of_eventuallyEq
  filter_upwards [closedBall_mem_nhds x hr] with z l
  rw [ev_orbit_average μ b hg, smooth, convolution_def]
  refine integral_congr_ae (Eventually.of_forall fun d => ?_)
  by_cases hd : b.normed μ d = 0
  · simp only [hd, zero_mul, lsmul_apply, zero_smul]
  have m : d ∈ closedBall (0 : W) b.rOut :=
    ball_subset_closedBall ((b.support_normed_eq (μ := μ)).subset hd)
  have mem : z - d ∈ K := ⟨(z,d),⟨l,m⟩,rfl⟩
  simp only [lsmul_apply, smul_eq_mul, indicator_of_mem mem, (hz l d m).1, Function.comp_apply]

end Kahler.Mollify
