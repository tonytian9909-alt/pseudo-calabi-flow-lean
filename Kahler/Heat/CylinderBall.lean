module

public import Kahler.Heat.CylinderInclusion
public import Kahler.InducedBall
public import Kahler.InducedRegularity

/-! # The intrinsic ball and the boundary of a closed cylinder

Equip the closed cylinder with the metric induced from a smooth extension
on the product with the entire line. No product formula for the metric
is required. The criterion below includes equality at the separation radius.
-/
@[expose] public section
noncomputable section
namespace Kahler.Cylinder
open Bundle Manifold Set
open scoped Manifold ENNReal ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  {u v : ℝ} [h : Fact (u < v)]
local notation "C" => (I.prod (𝓡∂ 1))
local notation "P" => (I.prod 𝓘(ℝ))

theorem not_boundary_iff [I.Boundaryless] (q : M × Icc u v) :
    q ∉ (C).boundary (M × Icc u v) ↔ inclusion q ∈ univ ×ˢ Ioo u v := by
  rw [boundary_product]
  constructor
  · intro away
    refine ⟨mem_univ _,lt_of_le_of_ne q.2.property.1 ?_,lt_of_le_of_ne q.2.property.2 ?_⟩
    · intro eq
      exact away ⟨mem_univ _,Or.inl (Subtype.ext eq.symm)⟩
    · intro eq
      exact away ⟨mem_univ _,Or.inr (Subtype.ext eq)⟩
  · rintro ⟨_,inside⟩ ⟨_,e⟩
    change u < q.2.val ∧ q.2.val < v at inside
    rcases e with e|e
    · exact inside.1.ne' (congrArg Subtype.val e)
    · exact inside.2.ne (congrArg Subtype.val e)

variable [FiniteDimensional ℝ E] [g : RiemannianBundle (fun p : M × ℝ => TangentSpace (I.prod 𝓘(ℝ)) p)]

/-- Restrict the ambient metric by the actual differential at both faces. -/
@[instance_reducible]
def tangentMetric : RiemannianBundle (fun p : M × Icc u v => TangentSpace C p) :=
  inducedTangentMetric C P inclusion (fun p => (mfderiv_inclusion_bijective I p).injective)

theorem smooth [IsManifold I ∞ M]
    [IsContMDiffRiemannianBundle P ∞ (E × ℝ) (fun p : M × ℝ => TangentSpace P p)] :
    letI := tangentMetric I (M := M) (u := u) (v := v)
    IsContMDiffRiemannianBundle C ∞ (E × EuclideanSpace ℝ (Fin 1))
      (fun p : M × Icc u v => TangentSpace C p) :=
  inducedTangentMetric_smooth C P inclusion
    (fun p => (mfderiv_inclusion_bijective I p).injective) (contMDiff_inclusion I)

theorem image_ball (p : M × Icc u v) (r : ℝ≥0∞) :
    letI := tangentMetric I (M := M) (u := u) (v := v)
    inclusion '' {q | riemannianEDist C p q < r} =
      pathBallWithin P (univ ×ˢ Icc u v) (inclusion p) r :=
  image_induced_ball C P (f := inclusion) (g := projection)
    (fun q => (mfderiv_inclusion_bijective I q).injective)
    ((contMDiff_inclusion I).of_le (by simp))
    ((contMDiffOn_projection I).of_le (by simp))
    (fun q => ⟨mem_univ _,q.2.property⟩) projection_inclusion
    (fun _ hq => inclusion_projection hq) p r

theorem boundary_distance_iff [I.Boundaryless] (p : M × Icc u v) (r : ℝ≥0∞) :
    letI := tangentMetric I (M := M) (u := u) (v := v)
    (∀ q ∈ (C).boundary (M × Icc u v), r ≤ riemannianEDist C p q) ↔
      pathBallWithin P (univ ×ˢ Icc u v) (inclusion p) r ⊆ univ ×ˢ Ioo u v := by
  let := tangentMetric I (M := M) (u := u) (v := v)
  rw [← image_ball I p r]
  constructor
  · rintro lower _ ⟨q,short,rfl⟩
    exact (not_boundary_iff I q).mp (fun hq => (lower q hq).not_gt short)
  · intro inside q edge
    exact le_of_not_gt fun short => (not_boundary_iff I q).mpr (inside ⟨q,short,rfl⟩) edge

end Kahler.Cylinder
