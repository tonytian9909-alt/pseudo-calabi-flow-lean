module

public import Kahler.Dbar.DbarEstimate
import Kahler.CoverSegment
import Kahler.CoordinateJacobian
import Kahler.WeightedLocalLp
import Kahler.LipschitzDbar
import Kahler.WeylDbar
import Mathlib.Tactic.NormNum

/-! # Unweighted holomorphic approximation on a coordinate ball

Take the flat metric and the flat quadratic weight in the weighted ∂̄
estimate. This gives an L² correction with a constant depending only on
the radius and the complex dimension. Centering the weight on the
ball and choosing its curvature after the radius gives quadratic scaling.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Metric MeasureTheory ComplexHessian ComplexCoordinates MatrixCalculus
open MixedGradient (mass mass_nonneg)
open PotentialChart (complexify)
open scoped ContDiff ComplexConjugate ComplexOrder

variable {ι : Type*} [Fintype ι]

theorem MixedGradient.mass_smooth : ContDiff ℝ ∞ (mass (ι := ι)) :=
  ContDiff.sum fun i _ => (contDiff_apply ℝ (fun _ : ι => ℂ) i).norm_sq ℂ

theorem MixedGradient.mass_le (z : ι → ℂ) :
    mass z ≤ Fintype.card ι * ‖z‖ ^ 2 := by
  simpa [mass] using Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z i) 2

variable [DecidableEq ι]

private theorem dz_proj (i j : ι) (z : ι → ℂ) :
    dz (X i) (Y i) (fun w => w j) z = if i = j then 1 else 0 := by
  let p : (ι → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj j
  change dz _ _ p z = _
  rw [dz, p.hasFDerivAt.fderiv]
  by_cases h : i = j
  · norm_num [h, p, X, Y, Complex.I_mul_I]
  · simp [p, X, Y, h, Ne.symm h]

theorem MixedGradient.dbar_mass (j : ι) :
    dbar (X j) (Y j) (complexify mass) = fun z => z j := by
  have eq : complexify (mass (ι := ι)) = fun z => ∑ i, z i * conj (z i) := by
    funext z
    simp only [complexify, mass, Complex.mul_conj', Complex.ofReal_sum, Complex.ofReal_pow]
  funext z
  let p (i : ι) : (ι → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj i
  have hp (i : ι) : DifferentiableAt ℝ (p i) z := (p i).differentiableAt
  have hc (i : ι) : DifferentiableAt ℝ (fun x => conj (p i x)) z :=
    Complex.conjCLE.differentiableAt.comp z (hp i)
  have term (i : ι) : dbar (X j) (Y j) (fun x => p i x * conj (p i x)) z =
      if j = i then z i else 0 := by
    have hd : dz (X j) (Y j) (p i) z = if j = i then 1 else 0 := dz_proj j i z
    rw [dbar_eq, ScalarHessian.dir_mul _ _ _ (hp i) (hc i), ← dbar_eq,
      ← conj_dz _ _ (hp i), hd, dbar, (p i).hasFDerivAt.fderiv]
    by_cases h : j = i
    · norm_num [h, p, X, Y, Complex.I_mul_I]
    · simp [p, X, Y, h, Ne.symm h]
  rw [eq]
  change dbar (X j) (Y j) (fun x => ∑ i, p i x * conj (p i x)) z = _
  calc
    _ = ∑ i, dbar (X j) (Y j) (fun x => p i x * conj (p i x)) z := by
      simp only [dbar, fderiv_fun_sum (fun i _ => (hp i).fun_mul (hc i)), _root_.sum_apply,
        Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    _ = _ := by simp [term]

theorem MixedGradient.gram_mass (z : ι → ℂ) : gram X Y (complexify mass) z = 1 := by
  ext i j : 1
  simp only [gram, metric, Matrix.of_apply, dbar_mass, dz_proj, Matrix.one_apply]

/-- The Levi matrix of the translated Gaussian exponent is constant. -/
theorem MixedGradient.gram_centered_mass (c : ℝ) (z y : ι → ℂ) :
    gram X Y (complexify fun x => c * mass (x - z)) y = c • (1 : Matrix ι ι ℂ) := by
  have reg : ContDiff ℝ 2 (complexify (mass (ι := ι))) :=
    Complex.ofRealCLM.contDiff.comp (mass_smooth.of_le (by simp))
  have shift : (fun x => x - z) = affine (-z) 1 := by
    funext x
    simp [affine, sub_eq_neg_add]
  let f := mass ∘ affine (-z) (1 : Matrix ι ι ℂ)
  have d : ContDiffAt ℝ 2 (complexify f) y :=
    reg.contDiffAt.comp y ((affine_smooth _ _).contDiffAt.restrict_scalars ℝ)
  have id : gram X Y (complexify f) y = 1 := by
    change gram X Y (complexify mass ∘ affine (-z) 1) y = _
    rw [gram_pullback (affine_smooth _ _).contDiffAt reg.contDiffAt, gram_mass, affine_jac]
    simp
  simp_rw [show ∀ x, x - z = affine (-z) 1 x from congrFun shift]
  change gram X Y (complexify fun x => c * f x) y = _
  simpa only [id, zero_mul, zero_smul, add_zero] using gram_real_linear X Y c 0 d d

theorem MatrixCalculus.dbarSquare_one (p : ι → ℂ) : dbarSquare 1 p = mass p := by
  rw [dbarSquare, inv_one, mul_one, MixedGradient.trace_tensor, Complex.ofReal_re]
  simp [mass]

/-- The coordinate L² density used to measure an antiholomorphic
derivative with respect to Haar measure. -/
def dbarMass (F : (ι → ℂ) → ℂ) (y : ι → ℂ) : ℝ :=
  ∑ j, ‖dbar (X j) (Y j) F y‖^2

theorem dbarMass_nonneg (F : (ι → ℂ) → ℂ) (y : ι → ℂ) : 0 ≤ dbarMass F y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem dbarMass_eq (F : (ι → ℂ) → ℂ) (y : ι → ℂ) :
    formEnergy mass (fun x j => dbar (X j) (Y j) F x) y = dbarMass F y := by
  rw [formEnergy, MixedGradient.gram_mass, dbarSquare_one]
  rfl

variable {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure] {z : ι → ℂ} {R : ℝ}
  {F : (ι → ℂ) → ℂ}

/-- The conjugate derivatives determine a nearby holomorphic function.
The bound is for squared norms, with no dependence on the input F. -/
theorem DbarL2.flat_correction (solve : DbarL2 ν) (hn : 0 < Fintype.card ι)
    (hr : 0 < R) (lip : LocallyLipschitzOn (ball z R) F)
    (int : IntegrableOn (dbarMass F) (ball z R) ν) :
    ∃ g : (ι → ℂ) → ℂ, (∀ y ∈ ball z R, ContDiffAt ℂ 2 g y) ∧
      IntegrableOn (fun y => ‖F y - g y‖^2) (ball z R) ν ∧
      (∫ y in ball z R, ‖F y - g y‖^2 ∂ν) ≤
        Real.exp 1 * (Fintype.card ι * R^2) * ∫ y in ball z R, dbarMass F y ∂ν := by
  let U := ball z R
  let B : ℝ := Fintype.card ι * R^2
  have hB : 0 < B := by unfold B; positivity
  let Ψ := fun y => B⁻¹ * mass (y - z)
  have sm : ContDiffOn ℝ ∞ mass U := MixedGradient.mass_smooth.contDiffOn
  have reg : ContDiffOn ℝ 2 Ψ U := (contDiff_const.mul
    ((MixedGradient.mass_smooth.of_le (by simp)).comp (contDiff_id.sub contDiff_const))).contDiffOn
  have curv (y) (_ : y ∈ U) :
      (gram X Y (complexify Ψ) y - B⁻¹ • gram X Y (complexify mass) y).PosSemidef := by
    rw [MixedGradient.gram_mass, MixedGradient.gram_centered_mass, sub_self]
    exact Matrix.PosSemidef.zero
  have data := lipschitz_weak_dbar ν isOpen_ball lip
  obtain ⟨u,weak,ii,upper⟩ := solve.solve_weak hn hr sm
    (by simp [MixedGradient.gram_mass, Matrix.PosDef.one]) (inv_pos.mpr hB)
    reg curv data (int.const_mul B) (by
      refine Filter.Eventually.of_forall fun y => ?_
      rw [← mul_assoc, inv_mul_cancel₀ hB.ne', one_mul, dbarMass_eq]
      exact mul_le_of_le_one_right (dbarMass_nonneg F y)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by positivity) (mass_nonneg _)))))
  obtain ⟨g,dg,eq⟩ := weak.representative isOpen_ball hn
  have diff : F - g =ᵐ[ν.restrict U] u := by
    filter_upwards [eq] with y hy
    rw [Pi.sub_apply,hy,Pi.sub_apply,sub_sub_cancel]
  have cont : ContinuousOn (F - g) U :=
    lip.continuousOn.sub fun y hy => (dg y hy).continuousAt.continuousWithinAt
  have cap : ∀ᵐ y ∂ν.restrict U, Ψ y ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    apply (inv_mul_le_iff₀ hB).mpr
    rw [mul_one]
    have dist : ‖y - z‖ ≤ R := by rw [← dist_eq_norm]; exact (mem_ball.mp hy).le
    exact (MixedGradient.mass_le _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) dist 2) (Nat.cast_nonneg _))
  have meas := cont.aestronglyMeasurable (μ := ν) measurableSet_ball
  obtain ⟨sq,bd⟩ := memLp_two_of_exp_bound (meas.congr diff) ii (Set.Subset.rfl) cap
  have err : (fun y => ‖F y - g y‖^2) =ᵐ[ν.restrict U] (fun y => ‖u y‖^2) :=
    diff.mono fun _ h => congrArg (fun v => ‖v‖^2) h
  refine ⟨g,dg,((memLp_two_iff_integrable_sq_norm (meas.congr diff)).mp sq).congr err.symm,?_⟩
  rw [integral_const_mul] at upper
  rw [integral_congr_ae err, mul_assoc]
  exact bd.trans (mul_le_mul_of_nonneg_left upper (Real.exp_pos _).le)

end Kahler
