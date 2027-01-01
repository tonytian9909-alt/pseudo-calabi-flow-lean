module

public import Kahler.DirichletFactor
public import Kahler.EnergyComparison
public import Kahler.DirichletCauchy

/-! # Fixed-slice comparison with the background Sobolev dual

All energy spaces have the same embedding in background L², and
the same scalar tests. Taking the dual reverses the comparison map.
The resulting bound on the source need not be uniform in the slice.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace M] [Fintype κ]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  {a : ComplexCover ι κ M} (b : a.Potential) (w : a.Partition)
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] (g : b.SameClass)
local notation "core" => b.dirichletCore w ν g
variable (k : b.SameClass)
local notation "other" => b.dirichletCore w ν k
local notation "bg" => b.dirichletCore w ν b.origin

theorem dirichlet_equiv :
    ∃ e : (core).Space ≃L[ℝ] (other).Space,
      (∀ ξ, e ((core).ofTest ξ) = (other).ofTest ξ) ∧
      (∀ u, (other).inclusion (e u) = (core).inclusion u) ∧
      ‖e.toContinuousLinearMap‖ ≤ Real.sqrt (g.val.dirichletFactor k.val) ∧
      ‖e.symm.toContinuousLinearMap‖ ≤ Real.sqrt (k.val.dirichletFactor g.val) :=
  (core).exists_equiv (other) (fun _ => rfl) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (b.dirichletCore_test_le w ν g k) (b.dirichletCore_test_le w ν k g)

theorem dirichlet_dual_equiv :
    ∃ e : ((other).Space →L[ℝ] ℝ) ≃L[ℝ] ((core).Space →L[ℝ] ℝ),
      (∀ F ξ, e F ((core).ofTest ξ) = F ((other).ofTest ξ)) ∧
      (∀ F, ‖e F‖ ≤ Real.sqrt (g.val.dirichletFactor k.val) * ‖F‖) ∧
      (∀ G, ‖e.symm G‖ ≤ Real.sqrt (k.val.dirichletFactor g.val) * ‖G‖) :=
  (core).exists_dual_equiv (other) (fun _ => rfl) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (b.dirichletCore_test_le w ν g k) (b.dirichletCore_test_le w ν k g)

/-- The continuous extension to all background tests is uniquely determined
by its values on classical tests. The energy factor has constant one. -/
theorem existsUnique_background_source (u : (core).Space) :
    ∃! F : (bg).Space →L[ℝ] ℝ,
      (∀ ξ, F ((bg).ofTest ξ) = shiftedEnergy (core).inclusion 0 u ((core).ofTest ξ)) ∧
      ‖F‖ ≤ Real.sqrt (b.dirichletFactor g.val) *
        Real.sqrt (shiftedEnergy (core).inclusion 0 u u) := by
  obtain ⟨e,test,le,_⟩ := b.dirichlet_dual_equiv w ν b.origin g
  let q := shiftedEnergy (core).inclusion 0 u
  refine ⟨e q,⟨test q,(le q).trans (mul_le_mul_of_nonneg_left
    (shiftedEnergy_zero_norm_le _ (core).inclusion_norm u) (Real.sqrt_nonneg _))⟩,?_⟩
  intro F hF
  apply ContinuousLinearMap.ext
  exact fun z => isClosed_property (bg).denseRange_ofTest
    (isClosed_eq F.continuous (e q).continuous)
    (fun ξ => (hF.1 ξ).trans (test q ξ).symm) z

end Kahler.ComplexCover.Potential
