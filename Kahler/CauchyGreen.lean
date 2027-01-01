module

public import Kahler.PolarDbar
public import Kahler.WirtingerIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-! # A smooth truncated Cauchy–Green transform

After polar substitution the singularity of the kernel cancels the
Jacobian. Every derivative in the base variable can be taken on the
translated datum. No differentiability of a singular kernel is used.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCoordinates
open ComplexHessian Set Function
open Complex (I)
open scoped ContDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "W" => (ι → ℂ)

def circleShift (i : ι) (r t : ℝ) : W :=
  ((r : ℂ) * Complex.exp ((t : ℂ) * I)) • X i

def cauchyIntegrand (g : W → ℂ) (i : ι) (z : W) (r t : ℝ) : ℂ :=
  (Complex.exp ((t : ℂ) * I))⁻¹ * g (z + circleShift i r t)

def cauchyAngular (g : W → ℂ) (i : ι) (z : W) (r : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..(2 * Real.pi), cauchyIntegrand g i z r t

def cauchyGreen (i : ι) (R : ℝ) (g : W → ℂ) (z : W) : ℂ :=
  (-(Real.pi : ℂ))⁻¹ * ∫ r in (0 : ℝ)..R, cauchyAngular g i z r

private theorem dbar_const_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} {x : E} (X Y : E) (c : ℂ) (df : DifferentiableAt ℝ f x) :
    dbar X Y (fun w => c * f w) x = c * dbar X Y f x := by
  rw [dbar, dbar, fderiv_const_mul df]
  simp
  ring

variable {g : (ι → ℂ) → ℂ} (s : ContDiff ℝ ∞ g) (i : ι)
include s

theorem smooth_cauchyIntegrand :
    ContDiff ℝ ∞ (fun p : (W × ℝ) × ℝ => cauchyIntegrand g i p.1.1 p.1.2 p.2) := by
  have dr : ContDiff ℝ ∞ (fun p : (W × ℝ) × ℝ => (p.1.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst.snd
  have dt : ContDiff ℝ ∞ (fun p : (W × ℝ) × ℝ => Complex.exp ((p.2 : ℂ) * I)) :=
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp
  exact (dt.inv (fun _ => Complex.exp_ne_zero _)).mul
    (s.comp (contDiff_fst.fst.add ((dr.mul dt).smul contDiff_const)))

theorem smooth_cauchyAngular : ContDiff ℝ ∞ (uncurry (cauchyAngular g i)) :=
  (smooth_cauchyIntegrand s i).parametric_intervalIntegral

theorem smooth_cauchyGreen (R : ℝ) : ContDiff ℝ ∞ (cauchyGreen i R g) :=
  contDiff_const.mul (smooth_cauchyAngular s i).parametric_intervalIntegral

theorem dbar_cauchyAngular (j : ι) (z : W) (r : ℝ) :
    dbar (X j) (Y j) (fun w => cauchyAngular g i w r) z =
      cauchyAngular (dbar (X j) (Y j) g) i z r := by
  let f (w : W) := cauchyIntegrand g i w r
  have df : ContDiff ℝ ∞ (uncurry f) :=
    (smooth_cauchyIntegrand s i).comp
      ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
  refine (dbar_intervalIntegral (f := f) _ _ isOpen_univ (mem_univ z)
    Real.two_pi_pos.le (df.of_le (by simp)).contDiffOn).trans ?_
  apply intervalIntegral.integral_congr
  intro t _
  let v := circleShift i r t
  have d := (s.differentiable (by simp) (z + v)).hasFDerivAt.comp z
    ((hasFDerivAt_id (𝕜 := ℝ) z).add_const v)
  change dbar _ _ (fun w => (Complex.exp ((t : ℂ) * I))⁻¹ * g (w + v)) z =
    _ * dbar _ _ g (z + v)
  have e : fderiv ℝ (fun w => g (w + v)) z = fderiv ℝ g (z + v) := d.fderiv
  rw [dbar_const_mul _ _ _ (f := fun w => g (w + v)) d.differentiableAt,dbar,e,dbar]

theorem dbar_cauchyGreen (j : ι) {R : ℝ} (hr : 0 ≤ R) (z : W) :
    dbar (X j) (Y j) (cauchyGreen i R g) z =
      cauchyGreen i R (dbar (X j) (Y j) g) z := by
  let F (w : W) := ∫ r in (0 : ℝ)..R, cauchyAngular g i w r
  have df : ContDiff ℝ ∞ F := (smooth_cauchyAngular s i).parametric_intervalIntegral
  refine (dbar_const_mul _ _ _ (df.differentiable (by simp) z)).trans ?_
  apply congrArg ((-(Real.pi : ℂ))⁻¹ * ·)
  refine (dbar_intervalIntegral (f := cauchyAngular g i) _ _ isOpen_univ (mem_univ z)
    hr ((smooth_cauchyAngular s i).of_le (by simp)).contDiffOn).trans ?_
  exact intervalIntegral.integral_congr fun r _ => dbar_cauchyAngular s i j z r

theorem cauchyGreen_solves {R : ℝ} (hr : 0 < R) (z : W)
    (vanish : ∀ t : ℝ, g (z + circleShift i R t) = 0) :
    dbar (X i) (Y i) (cauchyGreen i R g) z = g z := by
  rw [dbar_cauchyGreen s i i hr.le,cauchyGreen]
  exact (congrArg ((-(Real.pi : ℂ))⁻¹ * ·) (polar_dbar s i hr z vanish)).trans
    (inv_mul_cancel_left₀ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) _)

end Kahler.ComplexCoordinates
