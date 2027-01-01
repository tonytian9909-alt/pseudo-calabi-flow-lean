module

public import Kahler.W22Completion
public import Kahler.DirichletWeak
import Mathlib.Tactic.Linarith

/-! # Forgetting one derivative in the background Sobolev completion

The first derivatives are the same cotangent fields as in the energy
completion. The inclusion has norm at most one with our normalization
of the complex Dirichlet integral.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} (b : a.Potential) (w : a.Partition)
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

local notation "core" => b.dirichletCore w ν b.origin

def test4ToTest (a : ComplexCover ι κ X) : a.Test4 →ₗ[ℝ] a.Test :=
  Submodule.inclusion (show a.Test4 ≤ a.Test from fun v hv => Test4.twice ⟨v,hv⟩)

private theorem test4_energy_le (z : a.Test4) :
    ‖((core).ofTest.comp (test4ToTest a)) z‖ ≤ 1 * ‖b.toW22 ν z‖ := by
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [LinearMap.comp_apply, b.dirichletCore_norm_sq, b.testL2_norm_sq,
    b.norm_toW22, b.sobolevW22_sq]
  change (∫ x, z.val x ^ 2 ∂b.probability ν) + b.dirichlet ν z.val ≤ _
  linarith only [b.dirichlet_nonneg ν z.val,
    show 0 ≤ (∫ x, b.normalHessianSq z.val x ∂b.probability ν) from
      integral_nonneg (b.normalHessianSq_nonneg z.val)]

def w22ToEnergy : b.W22 ν →L[ℝ] EnergyCore.Space (core) :=
  ((core).ofTest.comp (test4ToTest a)).extendOfNorm (b.toW22 ν)

theorem norm_w22ToEnergy_le : ‖b.w22ToEnergy w ν‖ ≤ 1 :=
  LinearMap.opNorm_extendOfNorm_le (b.denseRange_toW22 ν) zero_le_one (b.test4_energy_le w ν)

@[simp] theorem w22ToEnergy_test (z : a.Test4) :
    b.w22ToEnergy w ν (b.toW22 ν z) = (core).ofTest (test4ToTest a z) :=
  LinearMap.extendOfNorm_eq (b.denseRange_toW22 ν) ⟨1,b.test4_energy_le w ν⟩ z

@[simp] theorem inclusion_w22ToEnergy (u : b.W22 ν) :
    (core).inclusion (b.w22ToEnergy w ν u) = b.w22ToL2 ν u := by
  refine (b.denseRange_toW22 ν).induction_on u (isClosed_eq
    ((core).inclusion.continuous.comp (b.w22ToEnergy w ν).continuous)
    (b.w22ToL2 ν).continuous) ?_
  intro z
  rw [b.w22ToEnergy_test, EnergyCore.inclusion_ofTest, b.w22ToL2_test]
  exact Lp.ext ((b.testL2_ae ν (test4ToTest a z)).trans (a.coeFn_test4ToLp _ 2 z).symm)

end Kahler.ComplexCover.Potential
