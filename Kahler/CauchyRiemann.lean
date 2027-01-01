module

public import Kahler.CoordinateJacobian
import Mathlib.Tactic.Ring

/-! # From the coordinate Cauchy–Riemann equations to complex regularity -/
@[expose] public section
namespace Kahler
open Filter ComplexCoordinates ComplexHessian
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {U : Set (ι → ℂ)} {f : (ι → ℂ) → ℂ}

namespace ComplexCoordinates

/-- The complex-linear part of the real derivative, with the same
Wirtinger convention as the complex Hessian. -/
noncomputable def dzLinear (f : (ι → ℂ) → ℂ) (y : ι → ℂ) : (ι → ℂ) →L[ℂ] ℂ :=
  ∑ j, dz (X j) (Y j) f y • (ContinuousLinearMap.proj (φ := fun _ => ℂ) j)

/-- At a real differentiability point, the Cauchy–Riemann equations
identify the full Fréchet derivative with its complex-linear part. -/
theorem hasFDerivAt_of_dbar_zero {y : ι → ℂ} (df : DifferentiableAt ℝ f y)
    (zero : ∀ j, dbar (X j) (Y j) f y = 0) : HasFDerivAt f (dzLinear f y) y := by
  refine hasFDerivAt_of_restrictScalars ℝ df.hasFDerivAt ?_
  ext v : 1
  change dzLinear f y v = fderiv ℝ f y v
  conv_rhs => rw [expand v]
  simp only [dzLinear, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have split : v j • X j = (v j).re • X j + (v j).im • Y j := by
    rw [Y_eq, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
  have dx : fderiv ℝ f y (X j) = dz (X j) (Y j) f y + dbar (X j) (Y j) f y := by
    unfold dz dbar
    ring
  have dy : fderiv ℝ f y (Y j) =
      Complex.I * (dz (X j) (Y j) f y - dbar (X j) (Y j) f y) := by
    unfold dz dbar
    ring_nf
    simp
  rw [split, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul,
    dx, dy, zero, add_zero, sub_zero, ← mul_assoc, ← add_mul, Complex.re_add_im, mul_comm]

end ComplexCoordinates

/-- The first derivatives inherit the equations by commuting ∂ and ∂̄.
At order one, continuity of the linear part only uses the original
real derivative. This proves the result at every positive finite order. -/
theorem contDiffAt_of_dbar_zero (n : ℕ) (op : IsOpen U)
    (reg : ∀ y ∈ U, ContDiffAt ℝ (n + 1) f y)
    (zero : ∀ y ∈ U, ∀ j, dbar (X j) (Y j) f y = 0) :
    ∀ y ∈ U, ContDiffAt ℂ (n + 1) f y := by
  induction n generalizing f
  all_goals
    intro y hy
    refine contDiffAt_succ_iff_hasFDerivAt.mpr
      ⟨dzLinear f, ⟨U, op.mem_nhds hy, fun z hz => hasFDerivAt_of_dbar_zero
        ((reg z hz).differentiableAt (by simp)) (zero z hz)⟩, ?_⟩
    unfold dzLinear
    apply ContDiffAt.sum
    intro j _hj
    apply ContDiffAt.smul_const
  case zero =>
    exact contDiffAt_zero.mpr (contDiffAt_zero.mp (contDiff_dz _ _ (reg y hy) le_rfl))
  case succ n ih =>
    simp only [Nat.cast_succ] at reg ⊢
    refine ih (fun z hz => contDiff_dz _ _ (reg z hz) le_rfl) ?_ y hy
    intro z hz i
    have eq : dbar (X i) (Y i) f =ᶠ[𝓝 z] fun _ => 0 :=
      (op.eventually_mem hz).mono fun w hw => zero w hw i
    have h₂ : ContDiffAt ℝ 2 f z := (reg z hz).of_le (by
      rw [add_assoc, one_add_one_eq_two]
      exact le_add_self)
    rw [← dz_dbar _ _ _ _ h₂, dz_congr _ _ eq]
    simp [dz]

/-- A real C² solution of the coordinate equations is complex C² on the open set. -/
theorem holomorphic_of_dbar_zero (op : IsOpen U) (reg : ContDiff ℝ 2 f)
    (zero : ∀ y ∈ U, ∀ j, dbar (X j) (Y j) f y = 0) :
    ∀ y ∈ U, ContDiffAt ℂ 2 f y :=
  contDiffAt_of_dbar_zero 1 op (fun _ _ => reg.contDiffAt) zero

end Kahler
