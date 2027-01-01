module

public import Kahler.ComplexFiberEnergy
public import Kahler.IntegrationByParts
import Kahler.UpperClassical
import Mathlib.Tactic.Ring

/-! # Integration by parts in a constant complex direction

Both the Hessian and the squared norm use the Wirtinger normalization.
The identity is valid through the zero set of a compactly supported test,
including for the unweighted energy.
-/
@[expose] public section
namespace Kahler
open ComplexHessian MeasureTheory
open PotentialChart (complexify)

namespace Green

/-- Two constant directions give Green's formula for a diagonal entry
of the complex Hessian. In particular no orthogonality assumption on
the directions or normalization of Haar volume is needed. -/
theorem wirtinger {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [ν.IsAddHaarMeasure] {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) (U V : E) :
    Green ν f (fun x => (dz U V (dbar U V (complexify f)) x).re)
      (fun x => ‖dz U V (complexify f) x‖ ^ 2) := by
  let v : Fin 2 → E := ![U,V]
  let D (i : Fin 2) (x : E) := fderiv ℝ f x (v i) / 4
  have df : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have smooth (i) : ContDiff ℝ 1 (D i) :=
    (df.clm_apply contDiff_const).div_const _
  have compact (i) : HasCompactSupport (D i) := by
    simp only [D,div_eq_mul_inv]
    exact (hc.fderiv_apply ℝ (v i)).mul_right
  have d (i) (x : E) : fderiv ℝ (D i) x (v i) =
      fderiv ℝ (fderiv ℝ f) x (v i) (v i) / 4 := by
    have h := df.differentiable one_ne_zero x
    simp only [D,div_eq_inv_mul]
    rw [fderiv_const_mul (h.clm_apply (differentiableAt_const _)) _,
      fderiv_clm_apply h (differentiableAt_const _)]
    simp
  have lap : (fun x => ∑ i, fderiv ℝ (D i) x (v i)) =
      (fun x => (dz U V (dbar U V (complexify f)) x).re) := by
    funext x
    rw [dz_dbar_diagonal (hf.contDiffAt), Complex.ofReal_re, Fin.sum_univ_two, d, d, add_div]
    rfl
  have pair : (fun x => ∑ i, fderiv ℝ f x (v i) * D i x) =
      (fun x => ‖dz U V (complexify f) x‖ ^ 2) := by
    funext x
    rw [Fin.sum_univ_two, dz, PotentialChart.fderiv_complexify, Complex.sq_norm,
      Complex.normSq_apply]
    simp [D, v, Complex.div_ofNat_re, Complex.div_ofNat_im]
    ring
  rw [← lap, ← pair]
  exact of_flux v D (hf.of_le (by norm_num)) smooth compact

/-- Testing with an integer power does not require positivity of the observable. -/
theorem nat_pow {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {f lap pair : X → ℝ}
    (h : Green μ f lap pair) (hf : Continuous f) (m : ℕ) :
    (m : ℝ) * (∫ x, f x ^ (m-1) * pair x ∂μ) =
      ∫ x, f x ^ m * (-lap x) ∂μ := by
  have eq := h (fun t => t ^ m) (fun t => (m:ℝ) * t ^ (m-1))
    (fun _ => hasDerivAt_pow m _) (continuous_const.mul (hf.pow _))
  simp only [mul_neg, integral_neg, eq, neg_neg, mul_assoc, integral_const_mul]

end Green

/-- The integration on a single fiber used in Tian–Zheng (5.30). -/
theorem line_energy {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (m : ℕ) :
    (m:ℝ) * (∫ w, f w ^ (m-1) * ‖dz 1 Complex.I (complexify f) w‖ ^ 2) =
      ∫ w, f w ^ m * (-(dz 1 Complex.I (dbar 1 Complex.I (complexify f)) w).re) :=
  (Green.wirtinger volume hf hc 1 Complex.I).nat_pow hf.continuous m

end Kahler
