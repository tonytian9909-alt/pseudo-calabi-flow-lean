module

public import Kahler.CoverResolvent
import Kahler.NormalizedMetric

/-! # Uniqueness for the Poisson equation on a connected cover

The volume used in Green's formula determines the kernel. A prescribed
mean against any probability measure then determines the constant.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace M]
  {a : ComplexCover ι κ M} {f g : M → ℝ}
  [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]

/-- The two means need only agree, without either one being zero. -/
theorem poisson_unique (u : a.Potential) {μ : Measure M} [IsProbabilityMeasure μ]
    (hf : a.Twice f) (hg : a.Twice g)
    (mean : (∫ x, f x ∂μ) = ∫ x, g x ∂μ)
    (lap : ∀ x, u.laplacian f x = u.laplacian g x) : f = g := by
  have hd : a.Twice (f - g) := fun i => (hf i).sub (hg i)
  have eq (x : M) : u.laplacian (f - g) x = 0 := by
    simpa only [one_mul, neg_one_mul, ← sub_eq_add_neg, lap, sub_self] using!
      u.laplacian_linear hf hg 1 (-1) x
  have integ {v : M → ℝ} (hv : a.Twice v) : Integrable v μ :=
    (a.continuous_test hv).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  funext x
  have constant : f - g = fun _ => f x - g x :=
    funext fun y => u.constant_of_laplacian_eq_zero MeasureTheory.volume hd eq y x
  have hm : (∫ y, (f - g) y ∂μ) = 0 := by
    simp only [Pi.sub_apply, integral_sub (integ hf) (integ hg), mean, sub_self]
  rw [constant, integral_const, probReal_univ, one_smul] at hm
  exact sub_eq_zero.mp hm

end Kahler.ComplexCover.Potential
