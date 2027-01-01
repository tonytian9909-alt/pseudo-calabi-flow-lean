module

public import Kahler.WeakDbar
import Kahler.LipschitzParts

/-! # The weak ∂̄ of locally Lipschitz functions

The two real integrations by parts enter with coefficients 1/2 and i/2
on both sides of the bilinear distribution pairing.
-/
@[expose] public section
namespace Kahler
open MeasureTheory ComplexCoordinates ComplexHessian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem lipschitz_weak_dbar (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    {U : Set (ι → ℂ)} {F : (ι → ℂ) → ℂ} (op : IsOpen U) (lip : LocallyLipschitzOn U F) :
    HasWeakDbar ν U F (fun y j => dbar (X j) (Y j) F y) := by
  have hf : LocallyIntegrableOn F U ν := lip.continuousOn.locallyIntegrableOn op.measurableSet
  have df := locallyIntegrableOn_fderiv_apply ν op lip
  refine ⟨hf, ?_, ?_⟩
  · intro j
    change LocallyIntegrableOn (dbar (X j) (Y j) F) U ν
    rw [dbar_eq]
    exact ((df (X j)).add ((df (Y j)).smul Complex.I)).smul (2 : ℂ)⁻¹
  intro j ψ smooth compact sub
  have left (v : ι → ℂ) := integrableOn_mul_test (df v) smooth.continuous compact sub
  have right (v : ι → ℂ) : IntegrableOn (fun y => F y * fderiv ℝ ψ y v) U ν :=
    integrableOn_mul_test hf ((smooth.continuous_fderiv (by simp)).clm_apply continuous_const)
      (compact.fderiv_apply ℝ v) ((tsupport_fderiv_apply_subset ℝ v).trans sub)
  have part := integral_fderiv_mul_eq ν op lip smooth compact sub
  have l (y : ι → ℂ) : dbar (X j) (Y j) F y * ψ y = (2 : ℂ)⁻¹ *
      (fderiv ℝ F y (X j) * ψ y + Complex.I * (fderiv ℝ F y (Y j) * ψ y)) := by
    rw [dbar_eq, dir, mul_assoc, add_mul, mul_assoc]
  have r (y : ι → ℂ) : F y * dbar (X j) (Y j) ψ y = (2 : ℂ)⁻¹ *
      (F y * fderiv ℝ ψ y (X j) + Complex.I * (F y * fderiv ℝ ψ y (Y j))) := by
    rw [dbar_eq, dir, mul_left_comm, mul_add, mul_left_comm (F y)]
  simp only [l, r, integral_const_mul]
  rw [integral_add (left (X j)) ((left (Y j)).const_mul _),
    integral_add (right (X j)) ((right (Y j)).const_mul _), integral_const_mul,
    integral_const_mul, part, part, mul_neg, ← neg_add, mul_neg]

end Kahler
