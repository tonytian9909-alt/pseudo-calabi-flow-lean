module

public import LCMA.PoissonUniqueness
public import Kahler.GreenStability

/-! # Identifying the mean-zero inverse with the distributional equation

Use the same testing convention for the shifted and unshifted problems.
An arbitrary L² solution can be identified as soon as its mean is fixed.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass} {t : ℝ}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

local notation "H" => Lp ℝ 2 (b.probability ν)

local notation "Z" => (centeredL2 (b.probability ν))

include w in
theorem isGreen_iff_distribution (g : b.SameClass) (G : Z →L[ℝ] Z) :
    b.IsGreen g.val ν G ↔ ∀ F : Z,
      -distributionL ν g (G F).val = testPairing b ν F.val := by
  obtain ⟨φ, rep⟩ := g.property
  unfold ComplexCover.Potential.IsGreen
  refine forall_congr' fun F => ?_
  rw [LinearMap.ext_iff]
  refine forall_congr' fun ξ => ?_
  change (⟪b.centeredOperator g.val ν ξ, G F⟫ =
    ⟪centerL2 (b.probability ν) (b.testL2 ν ξ), F⟫) ↔
    -⟪b.lcmaL2 g.val ν ξ, (G F).val⟫ = ⟪b.testL2 ν ξ, F.val⟫
  rw [real_inner_comm F, inner_centerL2, real_inner_comm (b.testL2 ν ξ)]
  change (⟪(b.centeredOperator g.val ν ξ).val, (G F).val⟫ = _) ↔ _
  rw [rep.centeredOperator_val w ν, inner_neg_left]

include w in
theorem green_solution (solve : b.PoissonTests g.val ν)
    {G : Z →L[ℝ] Z} (hg : b.IsGreen g.val ν G) (F : Z) (u : H) :
    (G F).val = u ↔ (∫ x, u x ∂b.probability ν) = 0 ∧
      -distributionL ν g u = testPairing b ν F.val := by
  have eq := (isGreen_iff_distribution w ν g G).mp hg F
  have mean := (mem_centeredL2 _).mp (G F).property
  constructor
  · rintro rfl
    exact ⟨mean, eq⟩
  rintro ⟨zero, sol⟩
  exact distributionL_unique ν (g := g) solve (mean.trans zero.symm)
    (neg_injective (eq.trans sol.symm))

end LCMA
