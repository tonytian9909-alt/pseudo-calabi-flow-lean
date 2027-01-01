module

public import Kahler.Heat.CylinderVolume

/-! # Identifying the Riemannian measure on a closed cylinder

The interior chart prescription does not see either face. On a countable
measurable cover, equality of the interior measures together with zero
mass on the boundary determines the entire measure, even for infinite mass.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set Manifold
open scoped Manifold

namespace Cylinder

variable {E H M κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M]
  {u v : ℝ} [Fact (u < v)] [Countable κ]

/-- A horizontal measurable cover suffices. The measures need only
agree on sets in one patch and strictly between the two faces. -/
theorem ext_of_null_boundary {U : κ → Set M} (cover : ∀ x, ∃ i, x ∈ U i)
    (meas : ∀ i, MeasurableSet (U i)) {μ ν : Measure (M × Icc u v)}
    (hμ : μ ((I.prod (𝓡∂ 1)).boundary (M × Icc u v)) = 0)
    (hν : ν ((I.prod (𝓡∂ 1)).boundary (M × Icc u v)) = 0)
    (local_eq : ∀ i S, MeasurableSet S → inclusion '' S ⊆ U i ×ˢ Ioo u v → μ S = ν S) :
    μ = ν := by
  let edge := (I.prod (𝓡∂ 1)).boundary (M × Icc u v)
  have medge : MeasurableSet edge := by
    unfold edge
    rw [boundary_product]
    exact MeasurableSet.univ.prod ((finite_singleton _).insert _).measurableSet
  let chart (i : κ) := U i ×ˢ (univ : Set (Icc u v))
  have all : (⋃ i, chart i) = univ := eq_univ_of_forall fun q => by
    obtain ⟨i,hi⟩ := cover q.1
    exact mem_iUnion.mpr ⟨i,hi,mem_univ _⟩
  apply Measure.ext_of_iUnion_eq_univ all
  intro i
  ext S hS
  rw [Measure.restrict_apply hS, Measure.restrict_apply hS,
    ← measure_sdiff_null hμ, ← measure_sdiff_null hν]
  apply local_eq i _ ((hS.inter ((meas i).prod MeasurableSet.univ)).diff medge)
  rintro _ ⟨q,hq,rfl⟩
  exact ⟨hq.1.2.1,((not_boundary_iff I q).mp hq.2).2⟩

end Cylinder

namespace ComplexCover.Potential

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Countable κ]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {a : ComplexCover ι κ X} {k : a.Potential} {l u v : ℝ} [Fact (u < v)] {hl : 0 < l}
local notation "J" => 𝓘(ℝ, ι → ℂ)
local notation "C" => (ModelWithCorners.prod J (𝓡∂ 1))

/-- Two Borel volumes with the same induced Gram densities in the
interior and no mass on the boundary coincide. -/
theorem IsCylinderVolume.unique {μ ν : Measure (X × Icc u v)}
    (p : k.IsCylinderVolume u v hl μ) (q : k.IsCylinderVolume u v hl ν) :
    letI := a.realAtlas
    μ ((C).boundary (X × Icc u v)) = 0 → ν ((C).boundary (X × Icc u v)) = 0 → μ = ν := by
  let := a.realAtlas
  intro hμ hν
  apply Cylinder.ext_of_null_boundary J (U := fun i => (a.e i).target)
    a.covers (fun i => (a.e i).open_target.measurableSet) hμ hν
  exact fun i S hS sub => (p i S hS sub).trans (q i S hS sub).symm

end ComplexCover.Potential
end Kahler
