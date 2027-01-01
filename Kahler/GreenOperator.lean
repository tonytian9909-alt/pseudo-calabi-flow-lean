module

public import Kahler.CenteredOperator
public import Kahler.CenteredL2Tests
public import Kahler.PoissonTest
public import Kahler.SymmetricResolvent
import Kahler.CenterTest

/-! # The inverse of the weighted negative Laplacian on mean-zero L²

The Hilbert space and the operation of subtracting the mean belong to the
reference metric. The energy and the Laplacian belong to the moving metric.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set
open scoped RealInnerProductSpace

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  [Fintype κ] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b k u : a.Potential} {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]
  {ψ φ : X → ℝ} {B L : ℝ} (w : a.Partition)

local notation "H" => (centeredL2 (b.probability ν))

theorem centeredTest_ae (b : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (ξ : a.Test) :
    (b.centeredTest ν ξ).val =ᵐ[b.probability ν]
      fun x => ξ.val x - ∫ y, ξ.val y ∂b.probability ν := by
  have eq := b.testL2_ae ν ξ
  filter_upwards [centerL2_ae (b.probability ν) (b.testL2 ν ξ), eq] with x hx he
  rw [he, integral_congr_ae eq] at hx
  exact hx

section Tests
variable (rep : b.Represents k ψ)
include w rep

theorem Represents.centeredOperator_eq (y : a.Test) {f : X → ℝ}
    (eq : ∀ x, -(Real.exp (b.ratio k x) * k.laplacian y.val x) = f x)
    {F : H} (ae : F.val =ᵐ[b.probability ν] f) :
    b.centeredOperator k ν y = F := by
  apply Subtype.ext
  rw [rep.centeredOperator_val w ν]
  apply Lp.ext
  filter_upwards [Lp.coeFn_neg (b.lcmaL2 k ν y), b.lcmaL2_ae k ν y, ae] with x h₁ h₂ h₃
  rw [h₁, Pi.neg_apply, h₂, h₃, eq]

theorem Represents.denseRange_centeredOperator (solve : b.PoissonTests k ν) :
    DenseRange (b.centeredOperator k ν) := by
  refine (a.denseRange_centeredTestL2 (b.probability ν)).mono ?_
  rintro _ ⟨f, rfl⟩
  obtain ⟨h, mean, eq⟩ := a.centeredTestL2_rep (b.probability ν) f
  obtain ⟨y, sol⟩ := solve h mean
  exact ⟨y, rep.centeredOperator_eq w y sol eq⟩

theorem Represents.centeredTest_norm_le {P : ℝ} (hp : 0 ≤ P)
    (poin : ∀ v, a.Twice v → (∫ x, v x ∂b.probability ν) = 0 →
      (∫ x, v x ^ 2 ∂b.probability ν) ≤ P * k.dirichlet ν v)
    (ξ : a.Test) : ‖b.centeredTest ν ξ‖ ≤ P * ‖b.centeredOperator k ν ξ‖ := by
  let m := ∫ y, ξ.val y ∂b.probability ν
  let v := fun x => ξ.val x - m
  have reg : a.Twice v := fun i => (ξ.property i).sub contDiffOn_const
  have eq : (b.centeredTest ν ξ).val =ᵐ[b.probability ν] v := b.centeredTest_ae ν ξ
  have mean : (∫ x, v x ∂b.probability ν) = 0 :=
    (integral_congr_ae eq.symm).trans ((mem_centeredL2 _).mp (b.centeredTest ν ξ).property)
  have shift : k.dirichlet ν v = k.dirichlet ν ξ.val := by
    unfold v dirichlet
    rw [k.gradEnergy_sub_const]
  have bound := poin v reg mean
  rw [← norm_sq_centeredL2 _ eq, shift, ← k.pairing_self w ν ξ.property,
    ← rep.centeredOperator_inner w ν ξ ξ, pow_two] at bound
  rcases (norm_nonneg (b.centeredTest ν ξ)).eq_or_lt with h|h
  · exact h.symm.le.trans (mul_nonneg hp (norm_nonneg _))
  apply (mul_le_mul_iff_left₀ h).mp
  rw [mul_assoc]
  exact bound.trans (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hp)

end Tests

variable (b k ν) in
/-- The definition tests only the equation. It includes neither symmetry
nor a norm estimate. -/
def IsGreen (G : H →L[ℝ] H) : Prop :=
  ∀ F ξ, ⟪b.centeredOperator k ν ξ, G F⟫ = ⟪b.centeredTest ν ξ, F⟫

variable {G R : ↥(centeredL2 (b.probability ν)) →L[ℝ] ↥(centeredL2 (b.probability ν))}

section Inverse
variable (rep : b.Represents k ψ) (solve : b.PoissonTests k ν)
include w rep solve

theorem Represents.green_unique (hg : b.IsGreen k ν G) (hr : b.IsGreen k ν R) : G = R :=
  ContinuousLinearMap.ext fun F => weak_solution_unique
    (rep.denseRange_centeredOperator w solve) (hg F) (hr F)

theorem Represents.green_apply (hg : b.IsGreen k ν G) (ξ : a.Test) :
    G (b.centeredOperator k ν ξ) = b.centeredTest ν ξ := by
  apply weak_solution_unique (rep.denseRange_centeredOperator w solve) (hg _)
  intro y
  rw [real_inner_comm (b.centeredOperator k ν ξ), rep.centeredOperator_inner w ν,
    rep.centeredOperator_inner w ν, k.pairing_comm w ν ξ.property y.property]

theorem Represents.green_selfAdjoint (hg : b.IsGreen k ν G) : IsSelfAdjoint G := by
  refine ContinuousLinearMap.isSelfAdjoint_iff'.mpr (rep.green_unique w solve ?_ hg)
  intro F ξ
  rw [ContinuousLinearMap.adjoint_inner_right, rep.green_apply w solve hg]

theorem Represents.green_of_poincare {P : ℝ} (hp : 0 ≤ P)
    (poin : ∀ v, a.Twice v → (∫ x, v x ∂b.probability ν) = 0 →
      (∫ x, v x ^ 2 ∂b.probability ν) ≤ P * k.dirichlet ν v) :
    ∃ G : H →L[ℝ] H, b.IsGreen k ν G ∧ ‖G‖ ≤ P := by
  have symm (x y : a.Test) :
      ⟪b.centeredOperator k ν x, b.centeredTest ν y⟫ =
      ⟪b.centeredTest ν x, b.centeredOperator k ν y⟫ := by
    rw [real_inner_comm (b.centeredOperator k ν y), rep.centeredOperator_inner w ν,
      rep.centeredOperator_inner w ν, k.pairing_comm w ν y.property x.property]
  obtain ⟨G, bound, eq, _⟩ := symmetric_inverse _ _ hp
    (rep.centeredTest_norm_le w hp poin) symm (rep.denseRange_centeredOperator w solve)
  exact ⟨G, eq, bound⟩

end Inverse

/-- A single bound on the entire log-density family gives one operator
norm bound. Only the fixed-slice solve is needed here. -/
theorem uniform_green (pi : UniformMovingPoincare (b.energyFamily w ν)) (B : ℝ) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ k ψ, b.Represents k ψ → b.PoissonTests k ν →
      (∀ x, |b.ratio k x| ≤ B) → ∃ G : H →L[ℝ] H, b.IsGreen k ν G ∧ ‖G‖ ≤ P := by
  obtain ⟨P, hp, est⟩ := pi.background B
  exact ⟨P, hp, fun _ _ rep solve cap =>
    rep.green_of_poincare w solve hp (rep.background_poincare w est cap)⟩

end Kahler.ComplexCover.Potential
