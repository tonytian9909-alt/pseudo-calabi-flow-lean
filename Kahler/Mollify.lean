module

public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Tactic.NormNum

/-! # Simultaneous approximation of values and second derivatives

The same normalized bump smooths the function and its real Hessian.
We choose the radius after fixing an open neighborhood of the support.
-/
@[expose] public section
namespace Kahler
open MeasureTheory ContinuousLinearMap Metric Set
open scoped Convolution ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Mollify
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  (b : ContDiffBump (0 : E))

noncomputable def smooth (f : E → F) := b.normed μ ⋆[lsmul ℝ ℝ, μ] f

theorem fderiv_smooth {f : E → F} (h : ContDiff ℝ 1 f) (k : HasCompactSupport f) :
    fderiv ℝ (smooth μ b f) = smooth μ b (fderiv ℝ f) := by
  funext x
  exact (k.hasFDerivAt_convolution_right (lsmul ℝ ℝ)
    ((b.contDiff_normed (n := 1)).continuous.locallyIntegrable (μ := μ)) h x).fderiv

theorem close [CompleteSpace F] {f : E → F} (h : Continuous f) (k : HasCompactSupport f)
    {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ p : ContDiffBump (0:E), p.rOut ≤ r →
      ∀ x, dist (smooth μ p f x) (f x) ≤ ε := by
  obtain ⟨r,hr,bound⟩ := Metric.uniformContinuous_iff.mp (k.uniformContinuous_of_continuous h) ε he
  refine ⟨r,hr,fun p hp x => ?_⟩
  exact p.dist_normed_convolution_le h.aestronglyMeasurable
    (fun _ hy => (bound ((mem_ball.mp hy).trans_le hp)).le)

theorem support {f : E → F} :
    tsupport (smooth μ b f) ⊆ cthickening b.rOut (tsupport f) := by
  refine closure_minimal ?_ isClosed_cthickening
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := support_convolution_subset_swap (f := b.normed μ) (g := f)
    (lsmul ℝ ℝ) (μ := μ) hx
  rw [b.support_normed_eq, mem_ball, dist_zero_right] at hz
  exact mem_cthickening_of_dist_le _ y _ _ (subset_tsupport f hy)
    (by simpa only [dist_eq_norm,add_sub_cancel_left] using hz.le)

end Mollify
open Mollify

/-- The approximant has compact support in the prescribed open set.
No measure or normalization is required of the caller. -/
theorem approximate_hessian [CompleteSpace F] {f : E → F} (h : ContDiff ℝ 2 f)
    (k : HasCompactSupport f) {U : Set E} (ho : IsOpen U) (hi : tsupport f ⊆ U)
    {ε : ℝ} (he : 0 < ε) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧
      ∀ x, dist (g x) (f x) ≤ ε ∧
        dist (fderiv ℝ (fderiv ℝ g) x) (fderiv ℝ (fderiv ℝ f) x) ≤ ε := by
  borelize E
  obtain ⟨r,hr,sub⟩ := k.isCompact.exists_cthickening_subset_open ho hi
  obtain ⟨p,hp,cv⟩ := close (.addHaar) h.continuous k he
  have df := h.fderiv_right (m := 1) (by norm_num)
  obtain ⟨q,hq,cd⟩ := close (.addHaar) (df.continuous_fderiv one_ne_zero) ((k.fderiv ℝ).fderiv ℝ) he
  have hd := lt_min hr (lt_min hp hq)
  let b : ContDiffBump (0:E) := ⟨_,_,half_pos hd,half_lt_self hd⟩
  refine ⟨smooth (.addHaar) b f,b.hasCompactSupport_normed.contDiff_convolution_left _
    b.contDiff_normed h.continuous.locallyIntegrable,b.hasCompactSupport_normed.convolution _ k,
    ((support _ b).trans (cthickening_mono (min_le_left _ _) _)).trans sub,fun x => ?_⟩
  rw [fderiv_smooth _ _ (h.of_le (by norm_num)) k, fderiv_smooth _ _ df (k.fderiv ℝ)]
  exact ⟨cv b ((min_le_right _ _).trans (min_le_left _ _)) x,
    cd b ((min_le_right _ _).trans (min_le_right _ _)) x⟩

end Kahler
