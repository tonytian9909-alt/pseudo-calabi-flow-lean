module

public import LCMA.L2Resolvent
public import LCMA.Resolvent
import Kahler.Heat.HeatLinearity

/-! # The error equation and the sign of the source

The test dual is algebraic. Only the last comparison requires the
weighted source to have a square-integrable representative.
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

variable (b) in
/-- An L² function paired with C² tests. -/
def testPairing : H →ₗ[ℝ] Module.Dual ℝ a.Test :=
  ((innerₗ H).comp (b.testL2 ν)).flip

/-- Move the operator onto the test function in the background measure. -/
def distributionL (g : b.SameClass) : H →ₗ[ℝ] Module.Dual ℝ a.Test :=
  ((innerₗ H).comp (b.lcmaL2 g.val ν)).flip

theorem testPairing_apply (u : H) (ξ : a.Test) :
    testPairing b ν u ξ = ∫ x, ξ.val x * u x ∂b.probability ν := by
  change ⟪b.testL2 ν ξ, u⟫ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [b.testL2_ae ν ξ] with x hx
  rw [hx,Real.inner_apply,mul_comm]

theorem distributionL_apply (g : b.SameClass) (u : H) (ξ : a.Test) :
    distributionL ν g u ξ =
      ∫ x, (Real.exp (b.ratio g.val x) * g.val.laplacian ξ.val x) * u x ∂b.probability ν := by
  change ⟪b.lcmaL2 g.val ν ξ, u⟫ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [b.lcmaL2_ae g.val ν ξ] with x hx
  rw [hx,Real.inner_apply,mul_comm]

section Dual
variable {ν}
variable {u v : Lp ℝ 2 (b.probability ν)}

theorem weakApprox_iff_dual :
    WeakApprox ν g t u v ↔ testPairing b ν v - t • distributionL ν g v = testPairing b ν u := by
  rw [LinearMap.ext_iff]
  unfold WeakApprox
  refine forall_congr' fun ξ => ?_
  rw [b.shiftedL2_apply, inner_sub_left, real_inner_smul_left]
  rfl

theorem WeakApprox.mean (h : WeakApprox ν g t u v) :
    (∫ x, v x ∂b.probability ν) = ∫ x, u x ∂b.probability ν := by
  have e := DFunLike.congr_fun (weakApprox_iff_dual.mp h) (a.constant 1)
  rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, testPairing_apply,
    distributionL_apply, testPairing_apply] at e
  simpa [ComplexCover.constant, g.val.laplacian_const] using e

/-- The error equation holds without any L² hypothesis on −Lu. -/
theorem weakApprox_iff_error (ht : t ≠ 0) :
    WeakApprox ν g t u v ↔
      t⁻¹ • testPairing b ν (u - v) - distributionL ν g (u - v) = -distributionL ν g u :=
  weakApprox_iff_dual.trans (resolvent_iff_error _ _ ht)

end Dual

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  (p : SlicePoisson g E Y) (ht : 0 < t)

local notation "R" => l2Resolvent w ν p ht

theorem l2Resolvent_mean (u : H) :
    (∫ x, R u x ∂b.probability ν) = ∫ x, u x ∂b.probability ν :=
  (l2Resolvent_weak w ν p ht u).mean

/-- The solution in transposition of the shifted source equation is unique.
No function representative of the source is needed. -/
theorem l2Resolvent_error_iff (u z : H) :
    t⁻¹ • testPairing b ν z - distributionL ν g z = -distributionL ν g u ↔ z = u - R u := by
  have eq := (weakApprox_iff_error ht.ne' (u := u) (g := g) (ν := ν) (v := u - z)).symm
  rw [sub_sub_cancel] at eq
  rw [eq, weakApprox_iff_eq w ν p ht]
  constructor
  · intro h
    rw [← h, sub_sub_cancel]
  · intro h
    rw [h, sub_sub_cancel]

/-- For square-integrable weighted source h = −Lu the error equals t Rₜ h.
The factor t is not included in Rₜ. -/
theorem l2Resolvent_error (u h : H) (src : -distributionL ν g u = testPairing b ν h) :
    u - R u = t • R h := by
  have eq := (l2Resolvent_error_iff w ν p ht u (u - R u)).mpr rfl
  rw [← map_smul, ← weakApprox_iff_eq w ν p ht, weakApprox_iff_dual, map_smul, ← src,
    ← eq, smul_sub, smul_inv_smul₀ ht.ne']

end LCMA
