module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Subspace

/-! # Mean-zero real L² on a probability space

Pairing with the constant one gives the integral as a continuous linear
functional. Its closed kernel inherits the Hilbert space structure. The
centering map is a retraction onto this kernel.
-/

@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- The mean as a functional on L² classes. -/
def meanL2 : Lp ℝ 2 μ →L[ℝ] ℝ :=
  innerSL ℝ (Lp.const 2 μ (1 : ℝ))

theorem meanL2_apply (f : Lp ℝ 2 μ) : meanL2 μ f = ∫ x, f x ∂μ := by
  rw [meanL2, innerSL_apply_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ)] with x hx
  rw [Real.inner_apply, hx, Function.const_apply, one_mul]

@[simp] theorem meanL2_const (c : ℝ) : meanL2 μ (Lp.const 2 μ c) = c := by
  rw [meanL2_apply, integral_congr_ae (Lp.coeFn_const 2 μ c)]
  simp [Function.const]

def centeredL2 : ClosedSubmodule ℝ (Lp ℝ 2 μ) :=
  ⟨(meanL2 μ).toLinearMap.ker, (meanL2 μ).isClosed_ker⟩

theorem mem_centeredL2 {f : Lp ℝ 2 μ} :
    f ∈ centeredL2 μ ↔ (∫ x, f x ∂μ) = 0 := by
  change meanL2 μ f = 0 ↔ _
  rw [meanL2_apply]

/-- Remove the entire constant mode in the original probability measure. -/
def centerL2 : Lp ℝ 2 μ →L[ℝ] ↥(centeredL2 μ) :=
  (ContinuousLinearMap.id ℝ (Lp ℝ 2 μ) - (Lp.constL 2 μ ℝ).comp (meanL2 μ)).codRestrict
    (centeredL2 μ).toSubmodule fun f => by
      change meanL2 μ (f - Lp.const 2 μ (meanL2 μ f)) = 0
      rw [map_sub, meanL2_const, sub_self]

theorem centerL2_val (f : Lp ℝ 2 μ) :
    (centerL2 μ f).val = f - Lp.const 2 μ (∫ x, f x ∂μ) := by
  rw [← meanL2_apply]
  rfl

theorem centerL2_ae (f : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, (centerL2 μ f).val x = f x - ∫ y, f y ∂μ := by
  rw [centerL2_val]
  filter_upwards [Lp.coeFn_sub f (Lp.const 2 μ (∫ y, f y ∂μ)),
    Lp.coeFn_const 2 μ (∫ y, f y ∂μ)] with x hx hc
  rw [hx, Pi.sub_apply, hc, Function.const_apply]

@[simp] theorem centerL2_eq (f : ↥(centeredL2 μ)) : centerL2 μ f.val = f := by
  apply Subtype.ext
  rw [centerL2_val, (mem_centeredL2 μ).mp f.property, map_zero, sub_zero]

theorem centerL2_surjective : Function.Surjective (centerL2 μ) :=
  fun f => ⟨f.val, centerL2_eq μ f⟩

end Kahler
