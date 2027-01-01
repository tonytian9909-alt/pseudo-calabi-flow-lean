module

public import Mathlib.Geometry.Manifold.Riemannian.PathELength
public import Mathlib.Topology.VectorBundle.Riemannian
public import Kahler.QuadraticBound

/-! # Induced tangent metrics and lengths of paths

An injective differential gives a positive pullback metric. In finite
dimension the induced norm gives the original tangent space topology.
The length identity uses only derivatives in the open time interval,
so it applies to paths that meet the boundary of a manifold.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Bundle Manifold MeasureTheory Set
open scoped Manifold RealInnerProductSpace ENNReal

variable {E F H K M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace K] (I : ModelWithCorners ℝ E H)
  (J : ModelWithCorners ℝ F K) [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace K N] [g : RiemannianBundle (fun y : N => TangentSpace J y)]
  (f : M → N) (inj : ∀ x, Function.Injective (mfderiv I J f x))

/-- The tangent metric induced by an immersion, including at the boundary. -/
@[instance_reducible]
def inducedTangentMetric : RiemannianBundle (fun x : M => TangentSpace I x) := by
  let D (x : M) := (mfderiv I J f x).comp (tangentSpaceCastModel I x).symm.toContinuousLinearMap
  let B (x : M) := (g.g.inner (f x)).bilinearComp (D x) (D x)
  have pos (x : M) (v : E) (hv : v ≠ 0) : 0 < B x v v := by
    apply g.g.pos
    have hd : Function.Injective (D x) := (inj x).comp (tangentSpaceCastModel I x).symm.injective
    exact fun eq => hv (hd (eq.trans (map_zero (D x)).symm))
  refine ⟨⟨B,fun x v w => g.g.symm _ (D x v) (D x w),pos,?_,?_⟩⟩
  · exact fun x => ((B x).continuous.clm_apply continuous_id).continuousAt
  · exact fun x => isVonNBounded_of_positive_form (B x) (pos x)

theorem inducedTangentMetric_inner (x : M) (v w : TangentSpace I x) :
    letI := inducedTangentMetric I J f inj
    ⟪v, w⟫ = ⟪mfderiv I J f x v, mfderiv I J f x w⟫ := by
  let := inducedTangentMetric I J f inj
  rfl

theorem inducedTangentMetric_norm (x : M) (v : TangentSpace I x) :
    letI := inducedTangentMetric I J f inj
    ‖v‖ = ‖mfderiv I J f x v‖ := by
  let := inducedTangentMetric I J f inj
  rw [norm_eq_sqrt_real_inner, inducedTangentMetric_inner I J f inj, norm_eq_sqrt_real_inner]

theorem inducedTangentMetric_pathELength (hf : MDifferentiable I J f)
    {γ : ℝ → M} {a b : ℝ} (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b)) :
    letI := inducedTangentMetric I J f inj
    pathELength I γ a b = pathELength J (f ∘ γ) a b := by
  let := inducedTangentMetric I J f inj
  rw [pathELength_eq_lintegral_mfderiv_Ioo, pathELength_eq_lintegral_mfderiv_Ioo]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have d := ((hγ t ⟨ht.1.le,ht.2.le⟩).contMDiffAt
    (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero
  rw [mfderiv_comp t (hf _) d, ContinuousLinearMap.comp_apply, eNorm_eq_iff_norm_eq]
  exact inducedTangentMetric_norm I J f inj _ _

end Kahler
