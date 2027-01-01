module

public import Kahler.SmoothPotential
import Kahler.AtlasSmooth
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # Smooth approximation of scalar obstacles

Approximation does not have to preserve a positivity condition. Yau's
equation is applied after the obstacle and the penalty have been chosen.
-/
@[expose] public section
namespace Kahler.ComplexCover
open Set
open scoped Manifold ContDiff

variable {ι κ M : Type*} [Fintype ι] [TopologicalSpace M] [T2Space M]
  (a : ComplexCover ι κ M) {f : M → ℝ}

theorem approximate_smooth_scalar [SigmaCompactSpace M] (cf : Continuous f)
    {ε : ℝ} (he : 0 < ε) :
    ∃ g, a.SmoothScalar g ∧ ∀ x, |g x - f x| < ε := by
  let := a.realAtlas
  let := a.realAtlas_smooth
  obtain ⟨g,h,_⟩ := cf.exists_contMDiff_approx 𝓘(ℝ, ι → ℂ) ⊤
    (continuous_const (y := ε)) (fun _ => he)
  refine ⟨g,fun i => ?_,fun x => by simpa only [Real.dist_eq] using h x⟩
  exact (g.contMDiff.comp_contMDiffOn (a.contMDiffOn_param_smooth i)).contDiffOn

end Kahler.ComplexCover
