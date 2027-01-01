module

public import Kahler.ComplexHessian
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Wirtinger derivatives of compact parameter integrals

Apply the same real-linear functional to the Fréchet derivative for
both signs. The continuity statement also provides integrability of
the differentiated integrand for subsequent applications of the FTC.
-/
@[expose] public section
namespace Kahler.ComplexHessian
open Set MeasureTheory

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableSpace P] [OpensMeasurableSpace P]
  {μ : Measure P} [IsFiniteMeasureOnCompacts μ]
  {U : Set E} {K : Set P} {F : E → P → ℂ} {z : E}

theorem dir_setIntegral (X Y : E) (s : ℂ) (op : IsOpen U) (hk : IsCompact K)
    (reg : ContDiffOn ℝ 1 (Function.uncurry F) (U ×ˢ K)) (hz : z ∈ U) :
    dir X Y s (fun w => ∫ t in K, F w t ∂μ) z =
      (∫ t in K, dir X Y s (fun w => F w t) z ∂μ) ∧
    ContinuousOn (fun t => dir X Y s (fun w => F w t) z) K := by
  let L : (E →L[ℝ] ℂ) →L[ℝ] ℂ :=
    (2 : ℂ)⁻¹ • (ContinuousLinearMap.apply ℝ ℂ X + s • ContinuousLinearMap.apply ℝ ℂ Y)
  have ct : ContinuousOn (fun t => fderiv ℝ (fun w => F w t) z) K :=
    (reg.fderiv_left op (n := 0)).continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨hz,ht⟩)
  refine ⟨?_,L.continuous.comp_continuousOn ct⟩
  have d := hasFDerivAt_integral_of_contDiffOn (μ := μ) (op.mem_nhds hz) hk
    hk.measure_lt_top.ne Subset.rfl reg
  change L (fderiv ℝ (fun w => ∫ t in K, F w t ∂μ) z) = _
  rw [d.fderiv]
  exact (L.integral_comp_comm (ct.integrableOn_compact hk)).symm

theorem dz_setIntegral (X Y : E) (op : IsOpen U) (hk : IsCompact K)
    (reg : ContDiffOn ℝ 1 (Function.uncurry F) (U ×ˢ K)) (hz : z ∈ U) :
    dz X Y (fun w => ∫ t in K, F w t ∂μ) z =
      (∫ t in K, dz X Y (fun w => F w t) z ∂μ) ∧
    ContinuousOn (fun t => dz X Y (fun w => F w t) z) K := by
  rw [dz_eq]
  exact dir_setIntegral X Y _ op hk reg hz

theorem dbar_setIntegral (X Y : E) (op : IsOpen U) (hk : IsCompact K)
    (reg : ContDiffOn ℝ 1 (Function.uncurry F) (U ×ˢ K)) (hz : z ∈ U) :
    dbar X Y (fun w => ∫ t in K, F w t ∂μ) z =
      (∫ t in K, dbar X Y (fun w => F w t) z ∂μ) ∧
    ContinuousOn (fun t => dbar X Y (fun w => F w t) z) K := by
  rw [dbar_eq]
  exact dir_setIntegral X Y _ op hk reg hz

end Kahler.ComplexHessian
