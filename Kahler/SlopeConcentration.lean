module

public import Kahler.LocalSlope
public import Mathlib.Probability.Moments.MGFAnalytic
import Kahler.HalfArgument
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Concentration from a local-slope Poincaré inequality

In complex units the Poincaré constant is 3c. In real units it is
3c/2. The exponential test at half the argument introduces another
factor 1/4. We use mathlib's cumulant generating function to compute
the derivative at zero. See Tian–Zheng (3.27)–(3.31).
-/
@[expose] public section
namespace Kahler
open ProbabilityTheory MeasureTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  {μ : Measure X} {d : X → X → ℝ} {f : X → ℝ} {c D a : ℝ}

/-- Estimate (3.29), before taking logarithms. -/
theorem SlopePoincare.half_mgf (pi : SlopePoincare μ d (3*c/2)) (hf : Continuous f)
    (lip : ∀ x y, |f y - f x| ≤ d x y) (t : ℝ) :
    (1 - 3/8*c*t^2) * mgf f μ t ≤ mgf f μ (t/2) ^ 2 := by
  let z x := Real.exp (t/2 * f x)
  have cz : Continuous z := (continuous_const.mul hf).rexp
  have e (x : X) : z x ^ 2 = Real.exp (t * f x) := by
    unfold z
    rw [div_mul_eq_mul_div,Real.exp_half,Real.sq_sqrt (Real.exp_pos _).le]
  have bound := pi z (fun x => |t/2| * z x) cz (continuous_const.mul cz)
    (fun x => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (slope_exp hf lip _)
  simp only [mul_pow, sq_abs, e, integral_const_mul] at bound
  change mgf f μ t - mgf f μ (t/2) ^ 2 ≤ 3*c/2 * ((t/2)^2 * mgf f μ t) at bound
  linarith only [bound]

private theorem log_half {x y z : ℝ} (hx : 0 < x) (hz : 0 ≤ z)
    (small : z ≤ 1/2) (ineq : (1 - 3/8*z) * x ≤ y^2) :
    Real.log x ≤ 2*Real.log y + z/2 := by
  have p : 0 < 1 - 3/8*z := by linarith
  have l := Real.log_le_log (mul_pos p hx) ineq
  rw [Real.log_mul p.ne' hx.ne',Real.log_pow] at l
  have g := Real.log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [Real.log_inv] at g
  have loss : (1 - 3/8*z)⁻¹ ≤ 1 + z/2 := by
    rw [inv_le_iff_one_le_mul₀ p]
    linarith only [mul_nonneg hz (sub_nonneg.mpr small),hz]
  push_cast at l
  linarith only [g,loss,l]

variable [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ]

theorem SlopePoincare.concentration (pi : SlopePoincare μ d (3*c/2))
    (hf : Continuous f) (lip : ∀ x y, |f y - f x| ≤ d x y)
    (center : (∫ x, f x ∂μ) = 0) (hc : 0 ≤ c) (small : c*D^2 ≤ 1/2)
    (ha : |a| ≤ D) : mgf f μ a ≤ Real.exp (c*a^2) := by
  have int (t : ℝ) : Integrable (fun x => Real.exp (t*f x)) μ :=
    (continuous_const.mul hf).rexp.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have inside : 0 ∈ interior (integrableExpSet f μ) :=
    mem_interior_iff_mem_nhds.mpr (Filter.Eventually.of_forall int)
  have diff := (analyticAt_cgf inside).differentiableAt.hasDerivAt
  rw [deriv_cgf_zero inside,center,zero_div] at diff
  apply (Real.log_le_iff_le_exp (mgf_pos (int a))).mp
  refine half_argument (cgf_zero (X := f) (μ := μ)) diff ?_ ha
  intro t ht
  have sq : t^2 ≤ D^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ht _
  refine log_half (y := mgf f μ (t/2)) (mgf_pos (int t)) (by positivity)
    ((mul_le_mul_of_nonneg_left sq hc).trans small) ?_
  rw [← mul_assoc]
  exact pi.half_mgf hf lip t

end Kahler
