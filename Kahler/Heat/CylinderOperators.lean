module

public import Kahler.Heat.CylinderVolume
public import Kahler.DomainTrace
public import Kahler.ProductGeometry.ProductHessianTrace

/-! # Computing the two restricted traces in interior coordinates

In the interior the actual parametrization of the cylinder is smooth
on a neighborhood. Comparing the pullbacks as germs permits one to
differentiate twice before contracting curvature, and to differentiate
the volume density in the scalar Laplacian.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Bundle Filter MatrixCalculus Set
open scoped Manifold Topology

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} (k : a.Potential) {l u v : ℝ} [Fact (u < v)]
local notation "E" => (ι → ℂ)
local notation "J" => 𝓘(ℝ, E)
local notation "P" => (ModelWithCorners.prod J 𝓘(ℝ))
local notation "C" => (ModelWithCorners.prod J (𝓡∂ 1))

theorem cylinder_metric_germ (hl : 0 < l) (q : X × Icc u v) (ht : q.2.val ∈ Ioo u v) :
    k.cylinderPullbackMetric u v hl (a.index q.1) =ᶠ[𝓝 (a.point q.1,q.2.val)]
      k.productPullbackMetric hl (a.index q.1) := by
  have mem := ((a.e (a.index q.1)).open_source.prod isOpen_Ioo).eventually_mem
    (show (a.point q.1,q.2.val) ∈ (a.e (a.index q.1)).source ×ˢ Ioo u v from
      ⟨a.point_mem _,ht⟩)
  exact mem.mono fun _ h => k.cylinderPullbackMetric_eq u v hl h.1 h.2

/-- Divergence in an interior coordinate system on the closed cylinder.
Only used when the real height is strictly between the two endpoints. -/
def cylinderLaplacian (hl : 0 < l) (V : X × Icc u v → ℝ) (q : X × Icc u v) : ℝ :=
  let i := a.index q.1
  let B := k.cylinderPullbackMetric u v hl i
  coordinateLaplacian B (gramDensity productCoordinateBasis B)
    (V ∘ a.cylinderParam u v i) (a.point q.1,q.2.val)

theorem cylinderLaplacian_eq (hl : 0 < l) {V : X × ℝ → ℝ}
    (q : X × Icc u v) (ht : q.2.val ∈ Ioo u v) :
    letI := a.realAtlas
    letI := a.realAtlas_smooth
    letI := k.productTangentMetric hl
    letI : IsContMDiffRiemannianBundle P 2 (E × ℝ) (fun p : X × ℝ => TangentSpace P p) :=
      k.metricRegular_two.product hl
    ContMDiffAt P 𝓘(ℝ) 2 V (Cylinder.inclusion q) →
    k.cylinderLaplacian hl (V ∘ Cylinder.inclusion) q =
      Domain.hessianTrace C P Cylinder.inclusion (Cylinder.mfderiv_inclusion_bijective J) V q := by
  let := a.realAtlas
  let := a.realAtlas_smooth
  let := k.productTangentMetric hl
  let _ : IsContMDiffRiemannianBundle P 2 (E × ℝ) (fun p : X × ℝ => TangentSpace P p) :=
    k.metricRegular_two.product hl
  intro reg
  rw [contMDiffAt_iff_source, ModelWithCorners.range_eq_univ,
    contMDiffWithinAt_iff_contDiffWithinAt,contDiffWithinAt_univ] at reg
  have he := Domain.hessianTrace_eq C P Cylinder.inclusion
    (Cylinder.mfderiv_inclusion_bijective J) V q
  have he' := hessianTrace_eq_coordinateLaplacian P productCoordinateBasis reg
  rw [k.product_chartForm_eq_pullback hl, k.product_chart_point, k.product_chart_test] at he'
  refine Eq.trans ?_ (he.trans he').symm
  have h := k.cylinder_metric_germ hl q ht
  refine coordinateLaplacian_congr _ _ _ h
    (h.mono fun _ eq => congrArg (fun g => Real.sqrt (productGram g).det) eq) ?_
  have mem : ∀ᶠ p : E × ℝ in 𝓝 (a.point q.1,q.2.val), p.2 ∈ Ioo u v :=
    continuousAt_snd.eventually (isOpen_Ioo.eventually_mem ht)
  exact mem.mono fun p hp => congrArg V (Cylinder.inclusion_projection
    (p := (a.e (a.index q.1) p.1,p.2)) ⟨mem_univ _,Ioo_subset_Icc_self hp⟩)

/-- The curvature trace restricted along the inclusion agrees at every
interior point with the Ricci contraction of the induced metric in
the chart whose last coordinate is actual height. -/
theorem cylinderRicci_eq (hl : 0 < l) (q : X × Icc u v) (ht : q.2.val ∈ Ioo u v) :
    letI := a.realAtlas
    letI := a.realAtlas_smooth
    letI := k.productTangentMetric hl
    letI : IsContMDiffRiemannianBundle P 2 (E × ℝ) (fun p : X × ℝ => TangentSpace P p) :=
      k.metricRegular_two.product hl
    ∀ V W : TangentSpace C q,
      let i := Cylinder.inclusion (M := X) (u := u) (v := v)
      let D := mfderiv C P i q
      let coord := tangentSpaceCastModel P (i q)
      LinearMap.trace ℝ _ (Domain.restrictEnd C P i (Cylinder.mfderiv_inclusion_bijective J) q
        (riemannEnd P (i q) (D V) (D W))) =
        ricciContraction (christoffel (k.cylinderPullbackMetric u v hl (a.index q.1)))
          (a.point q.1,q.2.val) (coord (D V)) (coord (D W)) := by
  let := a.realAtlas
  let := a.realAtlas_smooth
  let := k.productTangentMetric hl
  let _ : IsContMDiffRiemannianBundle P 2 (E × ℝ) (fun p : X × ℝ => TangentSpace P p) :=
    k.metricRegular_two.product hl
  intro V W i D coord
  have h := manifoldRicci_eq P (i q) (D V) (D W)
  rw [k.product_chartForm_eq_pullback hl, k.product_chart_point] at h
  have eq := k.cylinder_metric_germ hl q ht
  have tr := Domain.trace_restrictEnd C P i (Cylinder.mfderiv_inclusion_bijective J) q
    (riemannEnd P (i q) (D V) (D W))
  exact (tr.trans h).trans (ricciContraction_congr (coord (D V)) (coord (D W))
    (eq.symm.eventuallyEq_nhds.mono fun _ e => christoffel_congr e))

end Kahler.ComplexCover.Potential
