module

public import PCF.Stability.SequentialGap
public import Kahler.GradientHolomorphic
public import Kahler.DirichletLimit

/-! # The Rayleigh quotient for a family of Kähler metrics

A direction is a holomorphic gradient for one metric in the class.
It is held fixed when varying the metric of integration. The metric of
a test is indexed by a member of the compact set, while the direction
can be based anywhere in the class.
-/
@[expose] public section
noncomputable section
namespace PCF.ParabolicTheory.Stability
open Kahler Kahler.ComplexCover MeasureTheory Set

variable {ι κ M H : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b : H → a.Potential)

structure Direction (b : H → a.Potential) where
  base : H
  potential : a.Test4
  holomorphic : ∀ i, DifferentiableOn ℂ
    ((b base).chartMetricGradient potential.val i) (a.e i).source

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M]
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] (K : Set H)

def gradientTests : Rayleigh (K × a.Test4) (Direction b) where
  grad p := (b p.1.val).dirichlet ν p.2.val
  pure p := (b p.1.val).lichnerowiczEnergy ν p.2.val
  mean p := ∫ x, p.2.val x ∂(b p.1.val).probability ν
  pairing p z := (b z.base).integratedAction ν (b p.1.val) z.potential.val p.2.val

theorem gradientTests_nonneg (v : K × a.Test4) :
    0 ≤ (gradientTests b ν K).grad v ∧ 0 ≤ (gradientTests b ν K).pure v :=
  ⟨(b v.1.val).dirichlet_nonneg ν _, (b v.1.val).lichnerowiczEnergy_nonneg ν _⟩

theorem gradientTests_normalize (v : K × a.Test4)
    (hv : (gradientTests b ν K).admissible v) (pos : 0 < (gradientTests b ν K).grad v) :
    ∃ u, (gradientTests b ν K).admissible u ∧ (gradientTests b ν K).grad u = 1 ∧
      (gradientTests b ν K).pure u * (gradientTests b ν K).grad v =
        (gradientTests b ν K).pure v := by
  let g := b v.1.val
  let t := (Real.sqrt (g.dirichlet ν v.2.val))⁻¹
  have key : t ^ 2 * g.dirichlet ν v.2.val = 1 := by
    change 0 < g.dirichlet ν v.2.val at pos
    unfold t
    rw [inv_pow, Real.sq_sqrt pos.le, inv_mul_cancel₀ pos.ne']
  refine ⟨(v.1,t • v.2), ⟨?_,fun z => ?_⟩, (g.dirichlet_scale ν v.2 t).trans key, ?_⟩
  · exact (g.mean_scale ν v.2 t).trans (mul_eq_zero_of_right _ hv.1)
  · exact ((b z.base).integratedAction_smul ν g z.potential.val v.2.val t).trans
      (mul_eq_zero_of_right _ (hv.2 z))
  · change g.lichnerowiczEnergy ν (t • v.2).val * g.dirichlet ν v.2.val =
      g.lichnerowiczEnergy ν v.2.val
    rw [g.lichnerowiczEnergy_scale, mul_right_comm, key, one_mul]

/-- A zero-energy test provides its own direction. Holomorphicity is
deduced from the vanishing tensor in normal coordinates. -/
theorem gradientTests_kernel [CompactSpace M] [Nonempty M] :
    (gradientTests b ν K).kernel := by
  intro v _ zero
  have hol := ((b v.1.val).lichnerowiczEnergy_zero_iff_holomorphic ν v.2).mp zero
  exact ⟨⟨v.1.val,v.2,hol⟩, (b v.1.val).integratedAction_self ν (Test4.twice v.2)⟩

end PCF.ParabolicTheory.Stability
