module

public import Kahler.TensorDerivative
public import Kahler.RealMetricForm

/-! # Scalar fields and real metric tensors

The two transformations are continuous linear maps, so they can be applied
to fields and their derivatives. The metric uses the existing real form
of a complex matrix, including its factor of two and its slot order.
-/

@[expose] public section
noncomputable section
namespace Kahler.Covariant
open MatrixCalculus
open scoped Matrix.Norms.Operator

section
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

def scalarTensor : ℝ →L[ℝ] Tensor E 0 :=
  (continuousMultilinearCurryFin0 ℝ E ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem scalarTensor_apply (c : ℝ) (v : Fin 0 → E) :
    scalarTensor E c v = c := rfl

@[simp] theorem norm_scalarTensor (c : ℝ) : ‖scalarTensor E c‖ = ‖c‖ :=
  (continuousMultilinearCurryFin0 ℝ E ℝ).symm.norm_map c

/-- Uncurrying both slots preserves the operator norm. -/
def bilinearTensor : (E →L[ℝ] E →L[ℝ] ℝ) ≃ₗᵢ[ℝ] Tensor E 2 :=
  (continuousMultilinearCurryFin1 ℝ E (E →L[ℝ] ℝ)).symm.trans
    (continuousMultilinearCurryRightEquiv' ℝ 1 E ℝ).symm

@[simp] theorem bilinearTensor_apply (B : E →L[ℝ] E →L[ℝ] ℝ) (w : Fin 2 → E) :
    bilinearTensor E B w = B (w 0) (w 1) := rfl

end

variable (ι : Type*) [Fintype ι]

def metricTensor : Matrix ι ι ℂ →L[ℝ] Tensor (ι → ℂ) 2 :=
  (bilinearTensor (ι → ℂ)).toContinuousLinearEquiv.toContinuousLinearMap.comp realMetricFormCLM

theorem metricTensor_apply (A : Matrix ι ι ℂ) (u v : ι → ℂ) :
    metricTensor ι A ![u,v] = realMetricForm A u v := rfl

@[simp] theorem metricTensor_apply_args (A : Matrix ι ι ℂ) (w : Fin 2 → (ι → ℂ)) :
    metricTensor ι A w = realMetricForm A (w 0) (w 1) := rfl

@[simp] theorem norm_metricTensor (A : Matrix ι ι ℂ) :
    ‖metricTensor ι A‖ = ‖realMetricForm A‖ :=
  (bilinearTensor (ι → ℂ)).norm_map (realMetricForm A)

end Kahler.Covariant
