module

public import Kahler.Mollify
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Tactic.NormNum

/-! # Smoothing with separate bounds on each directional derivative

The local slope bound can depend on the base point and direction.
Only the radius on which increments are controlled must be uniform.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Filter Metric ContinuousLinearMap
open scoped Topology Convolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ}

/-- Convolution averages translated increments against a positive kernel of mass one. -/
private theorem Mollify.increment_le [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : ContDiffBump (0 : E))
    (h : Continuous f) {x d : E} {C : ℝ}
    (bound : ∀ y ∈ ball x b.rOut, |f (y + d) - f y| ≤ C) :
    |smooth μ b f (x + d) - smooth μ b f x| ≤ C := by
  let diff (y : E) := f (y + d) - f y
  have hd : Continuous diff := (h.comp (continuous_id.add continuous_const)).sub h
  have hc := (abs_nonneg _).trans (bound x (mem_ball_self b.rOut_pos))
  have estimate : dist (smooth μ b diff x) 0 ≤ C :=
    dist_convolution_le hc b.support_normed_eq.subset b.nonneg_normed b.integral_normed
      hd.aestronglyMeasurable (fun y hy => by
        simpa only [diff, Real.dist_eq, sub_zero] using bound y hy)
  have existsAt := (b.hasCompactSupport_normed (μ := μ)).convolutionExists_left_of_continuous_right
    (lsmul ℝ ℝ) ((b.contDiff_normed (n := 1)).continuous.locallyIntegrable (μ := μ)) h
  have eq : smooth μ b diff x = smooth μ b f (x + d) - smooth μ b f x := by
    simp only [smooth, convolution_def, diff, map_sub, sub_add_eq_add_sub,
      integral_sub (existsAt (x + d)).integrable (existsAt x).integrable]
  rwa [eq, Real.dist_eq, sub_zero] at estimate

/-- A single smooth approximation preserves all the prescribed directional bounds on K.
The allowable step size can be chosen separately for each point and each direction. -/
theorem approximate_directional {K : Set E} {A : E → E → ℝ}
    (h : Continuous f) (hc : HasCompactSupport f)
    (slope : ∃ p : ℝ, 0 < p ∧ ∀ x ∈ K, ∀ v : E, ∀ᶠ t : ℝ in 𝓝 0,
      ∀ y ∈ ball x p, |f (y + t • v) - f y| ≤ |t| * A x v)
    {ε : ℝ} (he : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ 2 g ∧ (∀ x, |g x - f x| ≤ ε) ∧
      ∀ x ∈ K, ∀ v : E, |fderiv ℝ g x v| ≤ A x v := by
  borelize E
  obtain ⟨p,hp,step⟩ := slope
  obtain ⟨q,hq,close⟩ := Mollify.close (.addHaar) h hc he
  have hr := lt_min hp hq
  let b : ContDiffBump (0 : E) := ⟨_,_,half_pos hr,half_lt_self hr⟩
  let g := Mollify.smooth (.addHaar) b f
  have hg : ContDiff ℝ 2 g := b.hasCompactSupport_normed.contDiff_convolution_left _
    b.contDiff_normed h.locallyIntegrable
  refine ⟨g,hg,fun x => ?_,fun x hx v => ?_⟩
  · exact (Real.dist_eq _ _).symm.trans_le (close b (min_le_right _ _) x)
  · have line := ((hg.differentiable (by norm_num) x).hasFDerivAt.hasLineDerivAt v)
    apply le_of_tendsto line.tendsto_slope_zero.abs
    filter_upwards [(step x hx v).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht hne
    change t ≠ 0 at hne
    rw [smul_eq_mul, abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr hne)]
    exact Mollify.increment_le (.addHaar) b h
      (fun y hy => ht y (ball_subset_ball (min_le_left _ _) hy))

end Kahler
