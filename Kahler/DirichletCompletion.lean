module

public import Kahler.EnergyCompletion
public import Kahler.ShiftedEnergy
public import Kahler.ShiftedL2

/-! # The Dirichlet completion in background volume

The Hilbert norm adds the background L² norm squared to the Dirichlet
integral in the moving metric. All tests, including constants, are used.
-/

@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory
open scoped RealInnerProductSpace

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} (b : a.Potential) (w : a.Partition)
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] (g : b.SameClass)

def dirichletCore : EnergyCore (↥a.Test) (Lp ℝ 2 (b.probability ν)) where
  A := b.testL2 ν
  D := b.shiftedL2 g.val ν 1
  injective := by
    intro x y eq
    rw [testL2_apply, testL2_apply] at eq
    exact Subtype.ext (funext (DFunLike.congr_fun (ContinuousMap.toLp_injective _ eq)))
  symm := by
    obtain ⟨_, rep⟩ := g.property
    exact rep.shiftedL2_symm w ν 1
  lower := by
    obtain ⟨_, rep⟩ := g.property
    intro ξ
    rw [rep.shiftedL2_energy w ν, one_mul]
    exact le_add_of_nonneg_right (g.val.dirichlet_nonneg ν _)

local notation "core" => b.dirichletCore w ν g

theorem dirichletCore_norm_sq (ξ : a.Test) :
    ‖(core).ofTest ξ‖ ^ 2 = ‖b.testL2 ν ξ‖ ^ 2 + g.val.dirichlet ν ξ.val := by
  obtain ⟨_, rep⟩ := g.property
  rw [← real_inner_self_eq_norm_sq ((core).ofTest ξ), (core).inner_ofTest]
  change ⟪b.shiftedL2 g.val ν 1 ξ, b.testL2 ν ξ⟫ = _
  rw [rep.shiftedL2_energy w ν, one_mul]

theorem shiftedEnergy_test (c : ℝ) (u : (core).Space) (ξ : a.Test) :
    shiftedEnergy (core).inclusion c u ((core).ofTest ξ) =
      c * ⟪b.testL2 ν ξ, (core).inclusion u⟫ - ⟪b.lcmaL2 g.val ν ξ, (core).inclusion u⟫ := by
  rw [shiftedEnergy_apply, real_inner_comm ((core).ofTest ξ), (core).pairing_ofTest,
    (core).inclusion_ofTest, real_inner_comm ((core).A ξ)]
  change ⟪b.shiftedL2 g.val ν 1 ξ, (core).inclusion u⟫ +
    (c - 1) * ⟪b.testL2 ν ξ, (core).inclusion u⟫ = _
  rw [shiftedL2_apply, inner_sub_left, one_smul]
  ring

end Kahler.ComplexCover.Potential
