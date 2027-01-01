module

public import Kahler.ComplexCoordinates
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-! # The polar integral for the Cauchy–Green operator

The angular derivative has integral zero for every positive radius.
We cancel the radius only after integrating around that circle. The
remaining integrand is continuous on the closed polar rectangle.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCoordinates
open ComplexHessian MeasureTheory Set Filter Function
open Complex (I)
open scoped ContDiff ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Polar

private def phase (t : ℝ) := Complex.exp ((t : ℂ) * I)

private theorem phase_cont : Continuous phase :=
  ((Complex.continuous_ofReal).mul continuous_const).cexp

private theorem phase_conj (t : ℝ) : conj (phase t) = (phase t)⁻¹ := by
  rw [phase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
    Complex.exp_neg]

omit [Fintype ι] in
private theorem rotate (L : (ι → ℂ) →L[ℝ] ℂ) (i : ι) (a : ℂ) :
    L (a • X i) + I * L (a • Y i) = conj a * (L (X i) + I * L (Y i)) := by
  have expand (u : ℂ) :
      L (u • X i) = (u.re : ℂ) * L (X i) + (u.im : ℂ) * L (Y i) := by
    have split : u • X i = u.re • X i + u.im • Y i := by
      rw [Y_eq, ← Complex.coe_smul, ← Complex.coe_smul u.im, smul_smul, ← add_smul,
        Complex.re_add_im]
    rw [split,map_add,map_smul,map_smul,Complex.real_smul,Complex.real_smul]
  have b : a • Y i = (a * I) • X i := by rw [Y_eq,smul_smul]
  rw [b,expand,expand,← Complex.re_add_im (conj a), Complex.conj_re, Complex.conj_im,
    Complex.mul_I_re,Complex.mul_I_im,Complex.ofReal_neg]
  ring_nf
  rw [Complex.I_sq]
  ring

private def point (i : ι) (z : ι → ℂ) (r t : ℝ) : ι → ℂ :=
  z + ((r : ℂ) * phase t) • X i

private def direction (g : (ι → ℂ) → ℂ) (i : ι) (z v : ι → ℂ) (r t : ℝ) : ℂ :=
  fderiv ℝ g (point i z r t) (phase t • v)

variable {g : (ι → ℂ) → ℂ} (s : ContDiff ℝ 1 g) (i : ι) (z : ι → ℂ)

include s

private theorem direction_cont (v : ι → ℂ) : Continuous (uncurry (direction g i z v)) := by
  have p : Continuous (uncurry (point i z)) :=
    continuous_const.add (((Complex.continuous_ofReal.comp continuous_fst).mul
      (phase_cont.comp continuous_snd)).smul continuous_const)
  exact ((s.continuous_fderiv one_ne_zero).comp p).clm_apply
    ((phase_cont.comp continuous_snd).smul continuous_const)

private theorem radial_deriv (r t : ℝ) :
    HasDerivAt (fun x => g (point i z x t)) (direction g i z (X i) r t) r := by
  have d : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 r := by
    simpa using! (Complex.ofRealCLM.hasDerivAt (x := r))
  have d' := (((d.mul_const (phase t)).smul_const (X i)).const_add z)
  rw [one_mul] at d'
  exact ((s.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt r d'

private theorem angular_deriv (r t : ℝ) :
    HasDerivAt (fun x => g (point i z r x)) ((r : ℂ) * direction g i z (Y i) r t) t := by
  have d : HasDerivAt (point i z r) (r • (phase t • Y i)) t := by
    have e := ((hasDerivAt_circleMap 0 r t).smul_const (X i)).const_add z
    simp only [circleMap_zero] at e
    rw [Y_eq,← Complex.coe_smul, smul_smul,smul_smul]
    exact e
  have h := (s.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t d
  rw [map_smul, Complex.real_smul] at h
  exact h

private theorem angular_zero {r : ℝ} (hr : 0 < r) :
    (∫ t in (0:ℝ)..(2 * Real.pi), direction g i z (Y i) r t) = 0 := by
  have c : Continuous (direction g i z (Y i) r) :=
    (direction_cont s i z (Y i)).comp (continuous_const.prodMk continuous_id)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => angular_deriv s i z r t)
    ((c.intervalIntegrable 0 (2 * Real.pi)).const_mul (r : ℂ))
  rw [intervalIntegral.integral_const_mul] at e
  have periodic : point i z r (2 * Real.pi) = point i z r 0 := by
    simp [point,phase,Complex.exp_two_pi_mul_I]
  rw [periodic,sub_self] at e
  exact (mul_eq_zero.mp e).resolve_left (Complex.ofReal_ne_zero.mpr hr.ne')

private theorem circle {r : ℝ} (hr : 0 < r) :
    (∫ t in (0:ℝ)..(2 * Real.pi), (phase t)⁻¹ * dbar (X i) (Y i) g (point i z r t)) =
      (∫ t in (0:ℝ)..(2 * Real.pi), direction g i z (X i) r t) / 2 := by
  have c (v : ι → ℂ) : Continuous (direction g i z v r) :=
    (direction_cont s i z v).comp (continuous_const.prodMk continuous_id)
  have eq (t : ℝ) :
      (phase t)⁻¹ * dbar (X i) (Y i) g (point i z r t) =
        (direction g i z (X i) r t + I * direction g i z (Y i) r t) / 2 := by
    unfold direction dbar
    rw [rotate, phase_conj, mul_div_assoc]
  simp_rw [eq]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    ((c (X i)).intervalIntegrable _ _) (((c (Y i)).intervalIntegrable _ _).const_mul I),
    intervalIntegral.integral_const_mul, angular_zero s i z hr, mul_zero, add_zero]

omit s in
private theorem swap {F : ℝ → ℝ → ℂ} (c : Continuous (uncurry F))
    {R T : ℝ} (hr : 0 ≤ R) (ht : 0 ≤ T) :
    (∫ r in (0:ℝ)..R, ∫ t in (0:ℝ)..T, F r t) =
      ∫ t in (0:ℝ)..T, ∫ r in (0:ℝ)..R, F r t := by
  simp_rw [intervalIntegral.integral_of_le hr,intervalIntegral.integral_of_le ht,
    ← integral_Icc_eq_integral_Ioc]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact c.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

end Polar

open Polar in
/-- Cauchy–Green along one coordinate line, with the outer boundary
term retained. The two integrations are with respect to dr and dt. -/
theorem polar_dbar_boundary {g : (ι → ℂ) → ℂ} (s : ContDiff ℝ 1 g)
    (i : ι) {R : ℝ} (hr : 0 < R) (z : ι → ℂ) :
    (∫ r : ℝ in (0:ℝ)..R, ∫ t : ℝ in (0:ℝ)..(2 * Real.pi),
      (Complex.exp ((t : ℂ) * I))⁻¹ *
        dbar (X i) (Y i) g (z + ((r : ℂ) * Complex.exp ((t : ℂ) * I)) • X i)) =
      (∫ t : ℝ in (0:ℝ)..(2 * Real.pi),
        g (z + ((R : ℂ) * Complex.exp ((t : ℂ) * I)) • X i) - g z) / 2 := by
  have c := direction_cont s i z (X i)
  have radial (t : ℝ) :
      (∫ r in (0:ℝ)..R, direction g i z (X i) r t) = g (point i z R t) - g z := by
    have ct : Continuous (fun r => direction g i z (X i) r t) :=
      c.comp (continuous_id.prodMk continuous_const)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => radial_deriv s i z r t) (ct.intervalIntegrable 0 R)]
    simp [point]
  calc
    _ = ∫ r in (0:ℝ)..R, (∫ t in (0:ℝ)..(2 * Real.pi), direction g i z (X i) r t) / 2 := by
      apply intervalIntegral.integral_congr_ae
      refine Eventually.of_forall fun r h => ?_
      rw [uIoc_of_le hr.le] at h
      exact circle s i z h.1
    _ = _ := by
      rw [intervalIntegral.integral_div, Polar.swap c hr.le Real.two_pi_pos.le]
      simp_rw [radial]
      rfl

/-- A vanishing boundary on the coordinate circle leaves only the
center value, with the sign for the kernel 1/(ζ − z). -/
theorem polar_dbar {g : (ι → ℂ) → ℂ} (s : ContDiff ℝ ∞ g) (i : ι)
    {R : ℝ} (hr : 0 < R) (z : ι → ℂ)
    (hz : ∀ t : ℝ, g (z + ((R : ℂ) * Complex.exp ((t : ℂ) * I)) • X i) = 0) :
    (∫ r : ℝ in (0:ℝ)..R, ∫ t : ℝ in (0:ℝ)..(2 * Real.pi),
      (Complex.exp ((t : ℂ) * I))⁻¹ *
        dbar (X i) (Y i) g (z + ((r : ℂ) * Complex.exp ((t : ℂ) * I)) • X i)) =
      -(Real.pi : ℂ) * g z := by
  rw [polar_dbar_boundary (s.of_le (by simp)) i hr z]
  simp_rw [hz]
  rw [intervalIntegral.integral_const, Complex.real_smul,sub_zero,
    Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

end Kahler.ComplexCoordinates
