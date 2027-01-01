module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Mean value bounds on embedded regions

The intrinsic ball in a region with boundary may have a simpler image
in the ambient manifold. Pull back the volume, without normalizing it.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set

/-- Transfer a mean value inequality from the embedded region to the
ambient integral. The volume outside the image need not vanish. -/
theorem mean_bound_of_comap {N M : Type*} [MeasurableSpace N] [MeasurableSpace M]
    {i : N → M} {μ : Measure M} {V : M → ℝ} {B : Set N} {S : Set M}
    (he : MeasurableEmbedding i) (hB : i '' B = S) (hi : IntegrableOn V S μ) {a C : ℝ}
    (h : IntegrableOn (V ∘ i) B (μ.comap i) →
      (μ.comap i).real B * a ≤ C * ∫ p in B, V (i p) ∂μ.comap i) :
    μ.real S * a ≤ C * ∫ p in S, V p ∂μ := by
  subst S
  have sub := image_subset_range i B
  rw [he.integrableOn_iff_comap sub, he.injective.preimage_image] at hi
  have eq := he.setIntegral_map (μ := μ.comap i) V (i '' B)
  rw [he.map_comap, Measure.restrict_restrict_of_subset sub, he.injective.preimage_image] at eq
  rw [eq, measureReal_def, ← he.comap_apply]
  exact h hi

end Kahler
