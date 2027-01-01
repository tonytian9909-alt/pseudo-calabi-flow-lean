module

public import Kahler.InducedMetric
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! # Smoothness of the induced Riemannian metric

Test a continuous bilinear form against two fixed vectors in a local frame.
Under a smooth immersion these local sections map to smooth vectors along
the immersion, whose inner product is taken in the ambient bundle.
-/
@[expose] public section
namespace Kahler
open Bundle Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

variable {E F H K M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace K N]

/-- Smoothness of a map into linear maps with finite-dimensional domain
can be checked on each fixed vector, also at boundary points. -/
theorem contMDiffAt_clm_apply_iff {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ F] {m : ℕ∞ω} {x : M} {A : M → F →L[ℝ] G} :
    ContMDiffAt I 𝓘(ℝ, F →L[ℝ] G) m A x ↔
      ∀ v, ContMDiffAt I 𝓘(ℝ, G) m (fun y => A y v) x := by
  simp only [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt,
    contDiffWithinAt_clm_apply, Function.comp_def]

variable (I J) [IsManifold I ∞ M] [IsManifold J ∞ N]

/-- A constant vector in local coordinates gives a smooth section near
the center of the chosen tangent trivialization. -/
theorem contMDiffAt_localVector (x : M) (v : E) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => TotalSpace.mk' E y ((trivializationAt E (TangentSpace I) x).symm y v)) x := by
  rw [contMDiffAt_section_iff]
  refine (contMDiffAt_const (c := v)).congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt E (TangentSpace I) x).open_baseSet.eventually_mem
    (mem_baseSet_trivializationAt E (TangentSpace I) x)] with y hy
  exact congrArg Prod.snd ((trivializationAt E (TangentSpace I) x).apply_mk_symm hy v)

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun y : N => TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N => TangentSpace J y)]

/-- The metric induced by a smooth immersion is smooth on the whole
source manifold, including the boundary. -/
theorem inducedTangentMetric_smooth (f : M → N)
    (inj : ∀ x, Function.Injective (mfderiv I J f x)) (hf : ContMDiff I J ∞ f) :
    letI := inducedTangentMetric I J f inj
    IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x) := by
  let := inducedTangentMetric I J f inj
  refine ⟨(inducedTangentMetric I J f inj).g.inner, ?_, fun _ _ _ => rfl⟩
  intro x
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, contMDiffAt_clm_apply_iff.mpr fun v =>
    contMDiffAt_clm_apply_iff.mpr fun w => ?_⟩
  let e := trivializationAt E (TangentSpace I) x
  let V (u : E) (y : M) := mfderiv I J f y (e.symm y u)
  have smooth (u : E) : ContMDiffAt I (J.prod 𝓘(ℝ, F)) ∞
      (fun y => TotalSpace.mk' F (f y) (V u y)) x :=
    (hf.contMDiff_tangentMap (m := ∞) (by simp)).contMDiffAt.comp x
      (contMDiffAt_localVector I x u)
  have pair := ContMDiffAt.inner_bundle (E := TangentSpace J) (b := f)
    (v := V v) (w := V w) (smooth v) (smooth w)
  refine pair.congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.eventually_mem
    (mem_baseSet_trivializationAt E (TangentSpace I) x)] with y hy
  rw [inCoordinates_apply_eq₂ (E₃ := Trivial M ℝ) hy hy (Set.mem_univ _)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_apply]
  rfl

end Kahler
