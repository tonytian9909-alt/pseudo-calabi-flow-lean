module

public import Kahler.InducedMetric
public import Kahler.PathBallWithin
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-! # Intrinsic balls in a region parametrized by an immersion

The inverse only needs to be C¹ on the image. In particular it can be
a projection which fails to be differentiable across the boundary.
-/
@[expose] public section
namespace Kahler
open Bundle Manifold Set
open scoped Manifold ENNReal

variable {E F H K M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace K] (I : ModelWithCorners ℝ E H)
  (J : ModelWithCorners ℝ F K) [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace K N] [RiemannianBundle (fun y : N => TangentSpace J y)]

theorem image_induced_ball {f : M → N} {g : N → M} {S : Set N}
    (inj : ∀ x, Function.Injective (mfderiv I J f x))
    (hf : ContMDiff I J 1 f) (hg : ContMDiffOn J I 1 g S)
    (into : ∀ x, f x ∈ S) (left : Function.LeftInverse g f) (right : EqOn (f ∘ g) id S)
    (x : M) (r : ℝ≥0∞) :
    letI := inducedTangentMetric I J f inj
    f '' {y | riemannianEDist I x y < r} = pathBallWithin J S (f x) r := by
  let := inducedTangentMetric I J f inj
  have len := fun {γ : ℝ → M} (h : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc 0 1)) =>
    inducedTangentMetric_pathELength I J f inj (hf.mdifferentiable one_ne_zero) h
  apply Set.Subset.antisymm
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨γ,hx,hy',reg,short⟩ :=
      exists_lt_of_riemannianEDist_lt (show riemannianEDist I x y < r from hy)
    exact ⟨f ∘ γ,congrArg f hx,congrArg f hy',hf.comp_contMDiffOn reg,
      (len reg).symm.trans_lt short,fun t _ => into (γ t)⟩
  · rintro y ⟨γ,hx,hy,reg,short,s⟩
    have lift := hg.comp reg s
    have heq : EqOn (f ∘ (g ∘ γ)) γ (Icc 0 1) := fun _ h => right (s h)
    have mem : y ∈ S := hy ▸ s (right_mem_Icc.mpr zero_le_one)
    refine ⟨g y,?_,right mem⟩
    have first : (g ∘ γ) 0 = x := (congrArg g hx).trans (left x)
    have bound := riemannianEDist_le_pathELength lift first (congrArg g hy) zero_le_one
    rw [len lift,pathELength_congr heq] at bound
    exact bound.trans_lt short

end Kahler
