module

public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # The inclusion of a closed cylinder in the product with the line

Projection is smooth on the cylinder. At either endpoint the differential of the
inclusion is still bijective on tangent spaces. The interval's unit tangent is
the one pointing towards increasing real height, even in the right chart.
-/
@[expose] public section
noncomputable section
namespace Kahler.Cylinder
open Set
open scoped Manifold ContDiff

variable {M : Type*} {u v : ℝ}

def inclusion : M × Icc u v → M × ℝ :=
  Prod.map id Subtype.val

variable [h : Fact (u < v)]

def projection : M × ℝ → M × Icc u v :=
  Prod.map id (projIcc u v h.out.le)

@[simp] theorem projection_inclusion (p : M × Icc u v) :
    projection (inclusion p) = p := by
  cases p
  simp [projection, inclusion]

theorem inclusion_projection {p : M × ℝ} (hp : p ∈ univ ×ˢ Icc u v) :
    inclusion (projection (u := u) (v := v) p) = p := by
  rcases p with ⟨x, t⟩
  have ht : t ∈ Icc u v := hp.2
  simp [projection, inclusion, projIcc_of_mem h.out.le ht]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]

theorem contMDiff_inclusion :
    ContMDiff (I.prod (𝓡∂ 1)) (I.prod 𝓘(ℝ)) ∞ (inclusion (M := M) (u := u) (v := v)) :=
  contMDiff_id.prodMap contMDiff_subtypeVal_Icc

theorem contMDiffOn_projection :
    ContMDiffOn (I.prod 𝓘(ℝ)) (I.prod (𝓡∂ 1)) ∞
      (projection (M := M) (u := u) (v := v)) (univ ×ˢ Icc u v) :=
  contMDiff_id.contMDiffOn.prodMap contMDiffOn_projIcc

theorem mfderiv_subtypeVal_bijective (z : Icc u v) :
    Function.Bijective (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc u v → ℝ) z) := by
  let D := mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc u v → ℝ) z
  have onto : Function.Surjective D := by
    intro t
    let r : ℝ := t
    refine ⟨r • (1 : TangentSpace (𝓡∂ 1) z), ?_⟩
    rw [map_smul, show D 1 = 1 from mfderiv_subtypeVal_Icc_one z]
    exact mul_one r
  have rank : Module.finrank ℝ (TangentSpace (𝓡∂ 1) z) =
      Module.finrank ℝ (TangentSpace 𝓘(ℝ) (z : ℝ)) := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = Module.finrank ℝ ℝ
    simp
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := D.toLinearMap) rank).mpr onto, onto⟩

theorem mfderiv_inclusion_bijective (p : M × Icc u v) :
    Function.Bijective (mfderiv (I.prod (𝓡∂ 1)) (I.prod 𝓘(ℝ)) inclusion p) := by
  have ds : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) Subtype.val p.2 :=
    (contMDiff_subtypeVal_Icc (n := 1) p.2).mdifferentiableAt one_ne_zero
  rw [inclusion, mfderiv_prodMap mdifferentiableAt_id ds, mfderiv_id]
  exact Function.bijective_id.prodMap (mfderiv_subtypeVal_bijective p.2)

end Kahler.Cylinder
