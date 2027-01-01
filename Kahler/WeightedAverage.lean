module

public import Kahler.Superposition
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Smooth integral functionals on a compact base -/
@[expose] public section
noncomputable section
namespace Kahler.WeightedAverage
open MeasureTheory Set Superposition
open scoped ContDiff

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

def integral : C(X,ℝ) →L[ℝ] ℝ := L1.integralCLM.comp (ContinuousMap.toLp 1 μ ℝ)

theorem integral_apply (f : C(X,ℝ)) : integral μ f = ∫ x, f x ∂μ := by
  rw [integral, ContinuousLinearMap.comp_apply, ← L1.integral_eq, L1.integral_eq_integral]
  exact integral_congr_ae (ContinuousMap.coeFn_toLp μ f)

def mass (f : C(X,ℝ)) := ∫ x, Real.exp (f x) ∂μ

def moment (z : C(X,ℝ) × C(X,ℝ)) := ∫ x, Real.exp (z.1 x) * z.2 x ∂μ

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
theorem exp_apply (f : C(X,ℝ)) (x : X) : subst Real.exp f x = Real.exp (f x) :=
  subst_apply Real.continuous_exp.continuousOn (fun _ => mem_univ _) x

omit [MeasurableSpace X] [BorelSpace X] in
theorem exp_smooth : ContDiff ℝ ∞ (subst Real.exp : C(X,ℝ) → C(X,ℝ)) :=
  contDiff_iff_contDiffAt.mpr fun f =>
    smoothAt isOpen_univ Real.contDiff_exp.contDiffOn f (fun _ => mem_univ _)

omit [IsFiniteMeasure μ] [CompactSpace X] [BorelSpace X] in
theorem mass_shift (f : C(X,ℝ)) (c : ℝ) :
    mass μ (f + c • (1 : C(X,ℝ))) = mass μ f * Real.exp c := by
  simp [mass, Real.exp_add, integral_mul_const]

theorem mass_smooth : ContDiff ℝ ∞ (mass μ) := by
  have e : mass μ = integral μ ∘ (subst Real.exp : C(X,ℝ) → C(X,ℝ)) := by
    funext f
    simp only [Function.comp_apply, integral_apply, exp_apply, mass]
  rw [e]
  exact (integral μ).contDiff.comp exp_smooth

theorem moment_smooth : ContDiff ℝ ∞ (moment μ) := by
  have e : moment μ = fun z : C(X,ℝ) × C(X,ℝ) => integral μ (subst Real.exp z.1 * z.2) := by
    funext z
    rw [integral_apply]
    simp only [moment, mul_apply, exp_apply]
  rw [e]
  exact (integral μ).contDiff.comp ((exp_smooth.comp contDiff_fst).mul contDiff_snd)

theorem mass_pos [NeZero μ] (f : C(X,ℝ)) : 0 < mass μ f :=
  integral_exp_pos (f.continuous.rexp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

theorem moment_shift (f g : C(X,ℝ)) (c : ℝ) :
    moment μ (f, g + c • (1 : C(X,ℝ))) = moment μ (f,g) + c * mass μ f := by
  have i := f.continuous.rexp.integrable_of_hasCompactSupport (μ := μ)
    (HasCompactSupport.of_compactSpace _)
  have j : Integrable (fun x => Real.exp (f x) * g x) μ := (f.continuous.rexp.mul g.continuous).integrable_of_hasCompactSupport (μ := μ)
    (HasCompactSupport.of_compactSpace _)
  simp [moment, mass, mul_add, integral_add j (i.mul_const c), integral_mul_const, mul_comm c]

end Kahler.WeightedAverage
