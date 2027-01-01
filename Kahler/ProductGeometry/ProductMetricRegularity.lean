module

public import Kahler.SmoothMetric
public import Kahler.ProductGeometry.ProductTangent
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! # Regularity of the tangent metric on the product with a line

In a fixed tangent trivialization, changing charts acts only on the
horizontal variables. The local bilinear form therefore depends affinely
on the corresponding local form of the base metric.
-/
@[expose] public section
namespace Kahler
open Bundle Filter
open scoped Manifold ContDiff Topology

theorem contDiff_productMetricForm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (l : ℝ) (m : ℕ∞ω) :
    ContDiff ℝ m (productMetricForm (E := V) l) := by
  refine contDiff_clm_apply_iff.mpr fun v => contDiff_clm_apply_iff.mpr fun w => ?_
  simp only [productMetricForm_apply]
  exact (contDiff_const.mul
    ((contDiff_id.clm_apply contDiff_const).clm_apply contDiff_const)).add contDiff_const

namespace ComplexCover
variable {ι κ X : Type*} [Fintype ι] [TopologicalSpace X] {a : ComplexCover ι κ X}
local notation "E" => (ι → ℂ)
local notation "F" => (E × ℝ)
local notation "J" => 𝓘(ℝ, E)
local notation "P" => (ModelWithCorners.prod J 𝓘(ℝ))

/-- The inverse trivialization changes the horizontal vector by the
base tangent transition and leaves the vertical component unchanged. -/
theorem product_tangent_symm_chart (p : X × ℝ) {q : X × ℝ}
    (hq : q.1 ∈ (a.e (a.index p.1)).target) (v : F) :
    letI := a.realAtlas
    letI := a.realAtlas_manifold
    tangentSpaceCastModel P q ((trivializationAt F (TangentSpace P) p).symm q v) =
      (tangentSpaceCastModel J q.1 ((trivializationAt E (TangentSpace J) p.1).symm q.1 v.1), v.2) := by
  let := a.realAtlas
  let := a.realAtlas_manifold
  have src : q ∈ (chartAt (ModelProd E ℝ) p).source := ⟨hq, Set.mem_univ _⟩
  have mem : q ∈ (trivializationAt F (TangentSpace P) p).baseSet := src
  rw [← Trivialization.symmL_apply (R := ℝ) _ mem,
    TangentBundle.symmL_trivializationAt_eq_core src, tangentBundleCore_coordChange_achart,
    ModelWithCorners.range_eq_univ, fderivWithin_univ, tangent_symm_chart p.1 hq]
  let z : F := ((a.e (a.index p.1)).symm q.1, q.2)
  let f := a.tr (a.index p.1) (a.index q.1)
  have atQ : a.e (a.index p.1) z.1 ∈ (a.e (a.index q.1)).target := by
    dsimp only [z]
    rw [(a.e _).right_inv hq]
    exact a.mem _
  have df : DifferentiableAt ℝ f z.1 :=
    ((a.transition _ _ _ ((a.e _).map_target hq) atQ).restrict_scalars ℝ).differentiableAt
      (by norm_num)
  change fderiv ℝ (Prod.map f (id : ℝ → ℝ)) z v = (fderiv ℝ f z.1 v.1, v.2)
  rw [(df.hasFDerivAt.prodMap z (hasFDerivAt_id _)).fderiv]
  rfl

namespace Potential
variable [DecidableEq ι] (k : a.Potential) {l : ℝ}

theorem productTangentMetric_inCoordinates (hl : 0 < l) (p : X × ℝ) {q : X × ℝ}
    (hq : q.1 ∈ (a.e (a.index p.1)).target) :
    letI := a.realAtlas
    letI := a.realAtlas_manifold
    letI := k.tangentMetric
    letI := k.productTangentMetric hl
    ContinuousLinearMap.inCoordinates F (TangentSpace P) (F →L[ℝ] ℝ)
      (fun t : X × ℝ => TangentSpace P t →L[ℝ] ℝ) p q p q ((k.productTangentMetric hl).g.inner q) =
      productMetricForm l (ContinuousLinearMap.inCoordinates E (TangentSpace J) (E →L[ℝ] ℝ)
        (fun t : X => TangentSpace J t →L[ℝ] ℝ) p.1 q.1 p.1 q.1 (k.tangentMetric.g.inner q.1)) := by
  let := a.realAtlas
  let := a.realAtlas_manifold
  let := k.tangentMetric
  let := k.productTangentMetric hl
  have mem : q ∈ (trivializationAt F (TangentSpace P) p).baseSet := ⟨hq, Set.mem_univ _⟩
  have base : q.1 ∈ (trivializationAt E (TangentSpace J) p.1).baseSet := hq
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  rw [inCoordinates_apply_eq₂ (E₃ := Trivial (X × ℝ) ℝ) mem mem (Set.mem_univ _),
    productMetricForm_apply, inCoordinates_apply_eq₂ (E₃ := Trivial X ℝ) base base (Set.mem_univ _)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_apply]
  let lift := (trivializationAt F (TangentSpace P) p).symm q
  change productMetricForm l
    (MatrixCalculus.realMetricForm (k.metric (a.index q.1) (a.point q.1)))
    (tangentSpaceCastModel P q (lift v)) (tangentSpaceCastModel P q (lift w)) = _
  unfold lift
  rw [product_tangent_symm_chart p hq, product_tangent_symm_chart p hq]
  rfl

def ProductMetricRegular (hl : 0 < l) (m : ℕ∞ω) : Prop :=
  letI := a.realAtlas
  letI := a.realAtlas_manifold
  letI := k.productTangentMetric hl
  IsContMDiffRiemannianBundle P m F (fun p : X × ℝ => TangentSpace P p)

variable {k}

/-- The product construction preserves the order of regularity. -/
theorem MetricRegular.product {m : ℕ∞ω} (h : k.MetricRegular m) (hl : 0 < l) :
    k.ProductMetricRegular hl m := by
  let := a.realAtlas
  let := a.realAtlas_manifold
  let := k.tangentMetric
  let := k.productTangentMetric hl
  obtain ⟨g,reg,hg⟩ := h.exists_contMDiff
  have eq : g = k.tangentMetric.g.inner := by
    funext x
    ext v w
    exact (hg x v w).symm
  subst g
  refine ⟨(k.productTangentMetric hl).g.inner,?_,fun _ _ _ => rfl⟩
  intro p
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id,?_⟩
  have base := ((contMDiffAt_hom_bundle _).mp (reg p.1)).2
  have proj : ContMDiffAt P J m Prod.fst p := contMDiffAt_fst
  have form := contMDiff_iff_contDiff.mpr (contDiff_productMetricForm (V := E) l m)
  refine (form.contMDiffAt.comp p (base.comp p proj)).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.tendsto.eventually ((a.e _).open_target.eventually_mem
    (a.mem p.1))] with q hq
  exact k.productTangentMetric_inCoordinates hl p hq

theorem Smooth.productMetricRegular (h : k.Smooth) (hl : 0 < l) :
    k.ProductMetricRegular hl ∞ :=
  h.metricRegular.product hl

end Potential
end ComplexCover
end Kahler
