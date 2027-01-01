module

public import Kahler.Heat.CylinderInclusion
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # The boundary of a closed cylinder has zero product volume -/
@[expose] public section
namespace Kahler
open Set MeasureTheory Fact.Manifold
open scoped Manifold

namespace Cylinder
variable {M : Type*} {u v : ℝ}

theorem measurableEmbedding [MeasurableSpace M] :
    MeasurableEmbedding (inclusion (M := M) (u := u) (v := v)) :=
  MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtypeVal measurableSet_Icc)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [I.Boundaryless] [h : Fact (u < v)]

theorem boundary_nonempty [Nonempty M] :
    ((I.prod (𝓡∂ 1)).boundary (M × Icc u v)).Nonempty := by
  rw [boundary_product]
  exact univ_nonempty.prod (insert_nonempty _ _)

theorem boundary_null [MeasurableSpace M] (μ : Measure M) :
    (μ.prod (volume : Measure ℝ)).comap inclusion
      ((I.prod (𝓡∂ 1)).boundary (M × Icc u v)) = 0 := by
  rw [measurableEmbedding.comap_apply, boundary_product]
  have sub : inclusion '' ((univ : Set M) ×ˢ ({⊥,⊤} : Set (Icc u v))) ⊆ univ ×ˢ ({u,v} : Set ℝ) := by
    rintro _ ⟨p,⟨_,ep⟩,rfl⟩
    refine ⟨mem_univ _,?_⟩
    rcases ep with e|e
    · exact Or.inl (congrArg Subtype.val e)
    · exact Or.inr (congrArg Subtype.val e)
  exact measure_mono_null sub (by
    rw [Measure.prod_prod, ((finite_singleton v).insert u).measure_zero, mul_zero])

end Cylinder

end Kahler
