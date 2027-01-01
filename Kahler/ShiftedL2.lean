module

public import Kahler.PoissonSegment
public import Mathlib.MeasureTheory.Function.L2Space

/-! # The shifted linearized Monge–Ampère operator on twice differentiable tests

Both the identity and the shifted operator take values in the same
background L² space. A change of measure in Green's identity gives the
Dirichlet form of the moving metric. The resulting lower bound is independent
of that metric and of the nonnegative scale, including the constant mode.
-/

@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory
open scoped RealInnerProductSpace

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} (b g : a.Potential)

/-- The linearization ρ Δ, expressed as a continuous scalar before passage
to equivalence classes in the background measure. -/
def lcmaTest : a.Test →ₗ[ℝ] C(X, ℝ) where
  toFun ξ := ⟨fun x => Real.exp (b.ratio g x) * g.laplacian ξ.val x,
    (b.continuous_ratio g).rexp.mul (g.continuous_laplacian ξ.property)⟩
  map_add' ξ η := by
    refine ContinuousMap.ext fun x => ?_
    have add := g.laplacian_linear ξ.property η.property 1 1 x
    simp only [one_mul] at add
    exact (congrArg (Real.exp (b.ratio g x) * ·) add).trans (mul_add _ _ _)
  map_smul' r ξ := by
    refine ContinuousMap.ext fun x => ?_
    have smul := g.laplacian_linear ξ.property ξ.property r 0 x
    simp only [zero_mul, add_zero] at smul
    exact (congrArg (Real.exp (b.ratio g x) * ·) smul).trans (mul_left_comm _ _ _)

theorem lcmaTest_apply (ξ : a.Test) (x : X) :
    b.lcmaTest g ξ x = Real.exp (b.ratio g x) * g.laplacian ξ.val x := rfl

variable [Fintype κ] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

/-- Inclusion of twice differentiable tests in background L². -/
def testL2 : a.Test →ₗ[ℝ] Lp ℝ 2 (b.probability ν) :=
  (ContinuousMap.toLp 2 (b.probability ν) ℝ).toLinearMap.comp
    ({ toFun := fun ξ => ⟨ξ.val, a.continuous_val ξ⟩
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : a.Test →ₗ[ℝ] C(X, ℝ))

def lcmaL2 : a.Test →ₗ[ℝ] Lp ℝ 2 (b.probability ν) :=
  (ContinuousMap.toLp 2 (b.probability ν) ℝ).toLinearMap.comp (b.lcmaTest g)

/-- The resolvent inverts this operator, with the time scale on the Laplacian. -/
def shiftedL2 (t : ℝ) : a.Test →ₗ[ℝ] Lp ℝ 2 (b.probability ν) :=
  b.testL2 ν - t • b.lcmaL2 g ν

theorem testL2_apply (ξ : a.Test) :
    b.testL2 ν ξ = ContinuousMap.toLp 2 (b.probability ν) ℝ
      (⟨ξ.val, a.continuous_val ξ⟩ : C(X, ℝ)) := rfl

theorem testL2_ae (ξ : a.Test) :
    b.testL2 ν ξ =ᵐ[b.probability ν] ξ.val := by
  rw [testL2_apply]
  exact ContinuousMap.coeFn_toLp _ _

theorem lcmaL2_ae (ξ : a.Test) :
    b.lcmaL2 g ν ξ =ᵐ[b.probability ν]
      fun x => Real.exp (b.ratio g x) * g.laplacian ξ.val x :=
  ContinuousMap.coeFn_toLp (b.probability ν) (b.lcmaTest g ξ)

theorem shiftedL2_apply (t : ℝ) (ξ : a.Test) :
    b.shiftedL2 g ν t ξ = b.testL2 ν ξ - t • b.lcmaL2 g ν ξ := rfl

theorem shiftedL2_eq (t : ℝ) (ξ : a.Test) (f : C(X, ℝ))
    (h : ∀ x, ξ.val x - t * (Real.exp (b.ratio g x) * g.laplacian ξ.val x) = f x) :
    b.shiftedL2 g ν t ξ = ContinuousMap.toLp 2 (b.probability ν) ℝ f := by
  rw [shiftedL2_apply, testL2_apply]
  change _ - t • ContinuousMap.toLp 2 (b.probability ν) ℝ (b.lcmaTest g ξ) = _
  rw [← map_smul, ← map_sub]
  exact congrArg _ (ContinuousMap.ext h)

theorem shiftedL2_ae (t : ℝ) (ξ : a.Test) :
    b.shiftedL2 g ν t ξ =ᵐ[b.probability ν]
      fun x => ξ.val x - t * (Real.exp (b.ratio g x) * g.laplacian ξ.val x) := by
  let f := (⟨ξ.val, a.continuous_val ξ⟩ : C(X, ℝ)) - t • b.lcmaTest g ξ
  rw [b.shiftedL2_eq g ν t ξ f (fun _ => rfl)]
  exact ContinuousMap.coeFn_toLp _ _

variable {b g} {φ : X → ℝ} (rep : b.Represents g φ) (w : a.Partition)
  (μ : Measure (ι → ℂ)) [μ.IsAddHaarMeasure]

include rep w

theorem Represents.lcmaL2_inner (ξ η : a.Test) :
    ⟪b.lcmaL2 g μ ξ, b.testL2 μ η⟫ = -g.pairing μ η.val ξ.val := by
  rw [testL2_apply, lcmaL2, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    MeasureTheory.ContinuousMap.inner_toLp, rep.pairing_reference w, ← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun x => by
    simp [lcmaTest_apply,mul_comm])

theorem Represents.shiftedL2_inner (t : ℝ) (ξ η : a.Test) :
    ⟪b.shiftedL2 g μ t ξ, b.testL2 μ η⟫ =
      ⟪b.testL2 μ ξ, b.testL2 μ η⟫ + t * g.pairing μ η.val ξ.val := by
  rw [shiftedL2_apply, inner_sub_left, real_inner_smul_left, rep.lcmaL2_inner w μ,
    mul_neg, sub_neg_eq_add]

theorem Represents.shiftedL2_symm (t : ℝ) (ξ η : a.Test) :
    ⟪b.shiftedL2 g μ t ξ, b.testL2 μ η⟫ = ⟪b.testL2 μ ξ, b.shiftedL2 g μ t η⟫ := by
  rw [real_inner_comm (b.shiftedL2 g μ t η), rep.shiftedL2_inner w μ,
    rep.shiftedL2_inner w μ, g.pairing_comm w μ η.property ξ.property,
    real_inner_comm (b.testL2 μ η)]

theorem Represents.shiftedL2_energy (t : ℝ) (ξ : a.Test) :
    ⟪b.shiftedL2 g μ t ξ, b.testL2 μ ξ⟫ =
      ‖b.testL2 μ ξ‖ ^ 2 + t * g.dirichlet μ ξ.val := by
  rw [rep.shiftedL2_inner w μ, real_inner_self_eq_norm_sq, g.pairing_self w μ ξ.property]

theorem Represents.testL2_norm_le {t : ℝ} (ht : 0 ≤ t) (ξ : a.Test) :
    ‖b.testL2 μ ξ‖ ≤ ‖b.shiftedL2 g μ t ξ‖ := by
  rcases (norm_nonneg (b.testL2 μ ξ)).eq_or_lt with h|h
  · exact h.symm.le.trans (norm_nonneg _)
  apply (mul_le_mul_iff_left₀ h).mp
  refine le_trans ?_ (real_inner_le_norm _ _)
  rw [rep.shiftedL2_energy w μ, pow_two]
  exact le_add_of_nonneg_right (mul_nonneg ht (g.dirichlet_nonneg μ _))

end Kahler.ComplexCover.Potential
