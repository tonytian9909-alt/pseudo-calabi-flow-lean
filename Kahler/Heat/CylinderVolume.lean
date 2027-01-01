module

public import Kahler.Heat.CylinderBall
public import Kahler.Heat.CylinderMeasure
public import Kahler.ProductGeometry.ProductGeometry

/-! # The Riemannian volume on interior charts of a closed cylinder

The real height itself is a coordinate away from both boundary faces.
Pulling the induced metric back by this parametrization recovers the
ambient product Gram matrix, with no change of the vertical volume unit.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Bundle Set MeasureTheory MatrixCalculus Filter
open scoped Manifold Topology

variable {ι κ X : Type*} [Fintype ι] [TopologicalSpace X] (a : ComplexCover ι κ X)
  (u v : ℝ) [Fact (u < v)]
local notation "E" => (ι → ℂ)
local notation "J" => 𝓘(ℝ, E)
local notation "P" => (ModelWithCorners.prod J 𝓘(ℝ))
local notation "C" => (ModelWithCorners.prod J (𝓡∂ 1))

def cylinderParam (i : κ) : E × ℝ → X × Icc u v :=
  Cylinder.projection ∘ Prod.map (a.e i) id

namespace Potential
variable {a} [DecidableEq ι] (k : a.Potential) {l : ℝ}

def cylinderPullbackMetric (hl : 0 < l) (i : κ) (p : E × ℝ) :
    (E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] ℝ :=
  letI := a.realAtlas
  letI := k.productTangentMetric hl
  let g := Cylinder.tangentMetric J (M := X) (u := u) (v := v)
  let f := a.cylinderParam u v i
  let D := (mfderiv P C f p).comp (tangentSpaceCastModel P p).symm.toContinuousLinearMap
  (g.g.inner (f p)).bilinearComp D D

theorem cylinderPullbackMetric_eq (hl : 0 < l) {i : κ} {p : E × ℝ}
    (hi : p.1 ∈ (a.e i).source) (ht : p.2 ∈ Ioo u v) :
    k.cylinderPullbackMetric u v hl i p = k.productPullbackMetric hl i p := by
  let := a.realAtlas
  let := k.productTangentMetric hl
  let e := Prod.map (a.e i) (id : ℝ → ℝ)
  let f := a.cylinderParam u v i
  let D := (tangentSpaceCastModel P p).symm.toContinuousLinearMap
  have dx := ((a.contMDiffOn_param i).contMDiffAt
    ((a.e i).open_source.mem_nhds hi)).mdifferentiableAt one_ne_zero
  have dt : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) id p.2 := mdifferentiableAt_id
  have he : MDifferentiableAt P P e p := dx.prodMap' dt
  have mem : univ ×ˢ Icc u v ∈ 𝓝 (e p) :=
    prod_mem_nhds univ_mem (Icc_mem_nhds ht.1 ht.2)
  have hf : MDifferentiableAt P C f p :=
    (((Cylinder.contMDiffOn_projection J).contMDiffAt mem).mdifferentiableAt (by simp)).comp p he
  have di : MDifferentiableAt C P Cylinder.inclusion (f p) :=
    (Cylinder.contMDiff_inclusion J).mdifferentiableAt (by simp)
  have eq : Cylinder.inclusion ∘ f =ᶠ[𝓝 p] e :=
    (he.continuousAt.eventually mem).mono fun _ h => Cylinder.inclusion_projection h
  change ((k.productTangentMetric hl).g.inner ((Cylinder.inclusion ∘ f) p)).bilinearComp
    ((mfderiv C P Cylinder.inclusion (f p) ∘L mfderiv P C f p) ∘L D)
    ((mfderiv C P Cylinder.inclusion (f p) ∘L mfderiv P C f p) ∘L D) = _
  rw [← mfderiv_comp p di hf, eq.mfderiv_eq, eq.eq_of_nhds]
  rfl

variable [MeasurableSpace X] [BorelSpace X]

/-- On each interior chart the volume is the pushforward of the Gram
density of the induced tangent metric. -/
def IsCylinderVolume (hl : 0 < l) (μ : Measure (X × Icc u v)) : Prop :=
  ∀ (i : κ) (S : Set (X × Icc u v)), MeasurableSet S →
    Cylinder.inclusion '' S ⊆ (a.e i).target ×ˢ Ioo u v →
    μ S = ∫⁻ p in ((a.e i).source ×ˢ Ioo u v) ∩ (a.cylinderParam u v i) ⁻¹' S,
      ENNReal.ofReal (Real.sqrt (productGram (k.cylinderPullbackMetric u v hl i p)).det)
        ∂(MeasureTheory.volume.prod (MeasureTheory.volume : Measure ℝ))

theorem IsProductVolume.cylinder {k : a.Potential} {hl : 0 < l} {μ : Measure (X × ℝ)}
    (h : k.IsProductVolume hl μ) :
    k.IsCylinderVolume u v hl (μ.comap Cylinder.inclusion) := by
  intro i S hS interior
  let e := (a.e i).prod (OpenPartialHomeomorph.refl ℝ)
  have emb : MeasurableEmbedding (Cylinder.inclusion (M := X) (u := u) (v := v)) :=
    Cylinder.measurableEmbedding
  have meas := emb.measurableSet_image.mpr hS
  have target : Cylinder.inclusion '' S ⊆ e.target :=
    interior.trans (prod_mono Subset.rfl (subset_univ _))
  have region : e.source ∩ e ⁻¹' (Cylinder.inclusion '' S) =
      ((a.e i).source ×ˢ Ioo u v) ∩ (a.cylinderParam u v i) ⁻¹' S := by
    ext p
    constructor
    · rintro ⟨hp, q, hq, eq⟩
      have mem := interior ⟨q, hq, eq⟩
      refine ⟨⟨hp.1, mem.2⟩, ?_⟩
      change Cylinder.projection (e p) ∈ S
      rwa [← eq, Cylinder.projection_inclusion]
    · rintro ⟨⟨hp, ht⟩, hs⟩
      exact ⟨⟨hp, mem_univ _⟩, a.cylinderParam u v i p, hs,
        Cylinder.inclusion_projection (p := e p) ⟨mem_univ _, Ioo_subset_Icc_self ht⟩⟩
  rw [emb.comap_apply]
  have restricted : μ (Cylinder.inclusion '' S) =
      μ.restrict e.target (Cylinder.inclusion '' S) := by
    rw [Measure.restrict_apply meas, inter_eq_self_of_subset_left target]
  rw [restricted, show μ.restrict e.target = _ from h i,
    chartMeasure_apply _ _ _ meas]
  have hm := chart_preimage_measurable e meas
  rw [region] at hm
  rw [region]
  refine setLIntegral_congr_fun hm fun p hp => ?_
  rw [k.cylinderPullbackMetric_eq u v hl hp.1.1 hp.1.2]
  rfl

end Potential
end Kahler.ComplexCover
