module

public import Kahler.FiberEnergy
public import Kahler.PotentialCharts
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Ring

/-! # Real and complex normalizations of the energy on a fiber

The area measure is unchanged. The only factor comes from the one-half
in the Wirtinger derivative, before any integration over the complex line.
-/
@[expose] public section
noncomputable section
namespace Kahler
open ComplexHessian MeasureTheory
open PotentialChart (complexify)

/-- Complexification commutes with real differentiation. At a point
of nondifferentiability, the real part gives the reverse implication
needed to identify both total derivatives with zero. -/
theorem PotentialChart.fderiv_complexify {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x : E) :
    fderiv ℝ (complexify f) x = Complex.ofRealCLM.comp (fderiv ℝ f x) := by
  by_cases hf : DifferentiableAt ℝ f x
  · exact Complex.ofRealCLM.fderiv_comp_left hf
  have hc : ¬ DifferentiableAt ℝ (complexify f) x :=
    fun h => hf (Complex.reCLM.differentiableAt.comp x h)
  rw [fderiv_zero_of_not_differentiableAt hc, fderiv_zero_of_not_differentiableAt hf,
    ContinuousLinearMap.comp_zero]

/-- The real operator norm of a real-valued covector on the complex plane. -/
theorem norm_sq_dual_eq_four (L : ℂ →L[ℝ] ℝ) :
    ‖L‖ ^ 2 = 4 * ‖((L 1 : ℂ) - Complex.I * (L Complex.I : ℂ)) / 2‖ ^ 2 := by
  rw [Complex.orthonormalBasisOneI.norm_dual L, Complex.sq_norm, Complex.normSq_apply]
  simp [Fin.sum_univ_two, Complex.div_ofNat_re, Complex.div_ofNat_im]
  ring

theorem norm_sq_fderiv_eq_four (f : ℂ → ℝ) (w : ℂ) :
    ‖fderiv ℝ f w‖ ^ 2 = 4 * ‖dz 1 Complex.I (complexify f) w‖ ^ 2 := by
  rw [dz, PotentialChart.fderiv_complexify]
  exact norm_sq_dual_eq_four _

variable {Y : Type*}

def complexFiberEnergy (χ : Y × ℂ → ℝ) (n : ℕ) (y : Y) : ℝ :=
  ∫ w : ℂ, χ (y,w) ^ (n-2) * ‖dz 1 Complex.I (complexify fun z => χ (y,z)) w‖ ^ 2

theorem fiberEnergy_eq_four (χ : Y × ℂ → ℝ) (n : ℕ) (y : Y) :
    fiberEnergy χ n y = 4 * complexFiberEnergy χ n y := by
  rw [fiberEnergy, complexFiberEnergy, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  change χ (y,w) ^ (n-2) * ‖fderiv ℝ (fun z => χ (y,z)) w‖ ^ 2 = _
  rw [norm_sq_fderiv_eq_four, mul_left_comm]

end Kahler
