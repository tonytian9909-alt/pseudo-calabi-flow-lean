module

public import Kahler.ComplexCoordinates
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An L² test estimate for one flat ∂̄ component

Use commutation and integration by parts to identify the two Wirtinger
energies, then apply a real directional Poincaré estimate on a strip.
Neither argument uses a solvability theorem for ∂̄.
-/
@[expose] public section
namespace Kahler
open MeasureTheory ComplexCoordinates ComplexHessian
open scoped ContDiff ComplexConjugate RealInnerProductSpace

section Directions
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (ν : Measure E) [ν.IsAddHaarMeasure]

private theorem test_parts {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {f g : E → 𝕜} (h : ContDiff ℝ 1 f) (c : HasCompactSupport f)
    (k : ContDiff ℝ 1 g) (v : E) :
    Integrable (fun x => fderiv ℝ f x v * g x) ν ∧
    Integrable (fun x => f x * fderiv ℝ g x v) ν ∧
    (∫ x, f x * fderiv ℝ g x v ∂ν) = -(∫ x, fderiv ℝ f x v * g x ∂ν) := by
  have l : Integrable (fun x => fderiv ℝ f x v * g x) ν :=
    (((h.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      k.continuous).integrable_of_hasCompactSupport (c.fderiv_apply ℝ v).mul_right
  have r : Integrable (fun x => f x * fderiv ℝ g x v) ν :=
    (h.continuous.mul ((k.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport c.mul_right
  exact ⟨l,r,integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable l r
    ((h.continuous.mul k.continuous).integrable_of_hasCompactSupport c.mul_right)
    (fun x _ => h.differentiable one_ne_zero x) (fun x _ => k.differentiable one_ne_zero x)⟩

private theorem dir_parts {f g : E → ℂ} (h : ContDiff ℝ 1 f) (c : HasCompactSupport f)
    (k : ContDiff ℝ 1 g) (v w : E) (s : ℂ) :
    (∫ x, f x * dir v w s g x ∂ν) = -(∫ x, dir v w s f x * g x ∂ν) := by
  obtain ⟨lv,rv,hv⟩ := test_parts ν h c k v
  obtain ⟨lw,rw',hw⟩ := test_parts ν h c k w
  have left (x : E) : f x * dir v w s g x =
      (2 : ℂ)⁻¹ * (f x * fderiv ℝ g x v + s * (f x * fderiv ℝ g x w)) := by
    unfold dir
    ring
  have right (x : E) : dir v w s f x * g x =
      (2 : ℂ)⁻¹ * (fderiv ℝ f x v * g x + s * (fderiv ℝ f x w * g x)) := by
    unfold dir
    ring
  simp_rw [left, right]
  rw [integral_const_mul, integral_const_mul, integral_add rv (rw'.const_mul _),
    integral_add lv (lw.const_mul _), integral_const_mul, integral_const_mul, hv, hw]
  ring

variable {ψ : E → ℂ}

/-- A compactly supported complex test has equal ∂ and ∂̄ energies
in each pair of constant directions. -/
theorem integral_dz_sq_eq_dbar_sq (v w : E) (sm : ContDiff ℝ 2 ψ)
    (cp : HasCompactSupport ψ) :
    (∫ x, ‖dz v w ψ x‖ ^ 2 ∂ν) = ∫ x, ‖dbar v w ψ x‖ ^ 2 ∂ν := by
  let g := fun x => conj (ψ x)
  have h : ContDiff ℝ 2 g := Complex.conjCLE.contDiff.comp sm
  have d : ContDiff ℝ 1 (dz v w g) :=
    contDiff_iff_contDiffAt.mpr fun _ => contDiff_dz _ _ h.contDiffAt (by norm_num)
  have b : ContDiff ℝ 1 (dbar v w g) :=
    contDiff_iff_contDiffAt.mpr fun _ => contDiff_dbar _ _ h.contDiffAt (by norm_num)
  have L := dir_parts ν (sm.of_le (by simp)) cp b v w (-Complex.I)
  have R := dir_parts ν (sm.of_le (by simp)) cp d v w Complex.I
  rw [← dz_eq] at L
  rw [← dbar_eq] at R
  have eq : dz v w (dbar v w g) = dbar v w (dz v w g) :=
    funext fun _ => dz_dbar _ _ _ _ h.contDiffAt
  rw [eq] at L
  have pair := neg_injective (L.symm.trans R)
  have dzc (x : E) : dz v w g x = conj (dbar v w ψ x) :=
    (conj_dbar _ _ (sm.differentiable (by simp) x)).symm
  have dbc (x : E) : dbar v w g x = conj (dz v w ψ x) :=
    (conj_dz _ _ (sm.differentiable (by simp) x)).symm
  apply Complex.ofReal_injective
  simpa only [dzc, dbc, Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal] using pair

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem sq_support (cp : HasCompactSupport ψ) :
    HasCompactSupport (fun x => ‖ψ x‖ ^ 2) :=
  cp.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem strip_bound (v : E) {R : ℝ} {x : E} {y : ℝ}
    (h : DifferentiableAt ℝ ψ x) (hy : x ∈ tsupport ψ → |y| ≤ R) :
    -(fderiv ℝ (fun z => ‖ψ z‖ ^ 2) x v * y) ≤
      ‖ψ x‖ ^ 2 / 2 + 2 * R^2 * ‖fderiv ℝ ψ x v‖ ^ 2 := by
  have hdiff : fderiv ℝ (fun z => ‖ψ z‖ ^ 2) x v = 2 * ⟪ψ x, fderiv ℝ ψ x v⟫ := by
    rw [h.hasFDerivAt.norm_sq.fderiv]
    simp [two_mul]
    ring
  rw [hdiff]
  by_cases hx : x ∈ tsupport ψ
  · calc
      _ ≤ |2 * ⟪ψ x, fderiv ℝ ψ x v⟫ * y| := neg_le_abs _
      _ ≤ 2 * (‖ψ x‖ * ‖fderiv ℝ ψ x v‖) * R := by
        rw [abs_mul, abs_mul, abs_two]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) zero_le_two)
          (hy hx) (abs_nonneg _) (by positivity)
      _ ≤ _ := by nlinarith only [sq_nonneg (‖ψ x‖ - 2 * R * ‖fderiv ℝ ψ x v‖)]
  · simp [image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx]

/-- On a strip of half-width R, integration against an affine coordinate
with directional derivative one gives a squared Poincaré constant 4R². -/
theorem test_poincare_strip (v : E) (l : E →L[ℝ] ℝ) (hl : l v = 1) (c R : ℝ)
    (sm : ContDiff ℝ 1 ψ) (cp : HasCompactSupport ψ)
    (bd : ∀ x ∈ tsupport ψ, |l x - c| ≤ R) :
    (∫ x, ‖ψ x‖ ^ 2 ∂ν) ≤ (2 * R)^2 * ∫ x, ‖fderiv ℝ ψ x v‖ ^ 2 ∂ν := by
  have q := sm.norm_sq ℝ
  have qc := sq_support cp
  have d : Integrable (fun x => ‖fderiv ℝ ψ x v‖ ^ 2) ν :=
    (((sm.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.pow
      2).integrable_of_hasCompactSupport (sq_support (cp.fderiv_apply ℝ v))
  have i := q.continuous.integrable_of_hasCompactSupport qc (μ := ν)
  have k : ContDiff ℝ 1 (fun x => l x - c) := l.contDiff.sub contDiff_const
  obtain ⟨left,_,parts⟩ := test_parts ν q qc k v
  have deriv (x : E) : fderiv ℝ (fun y => l y - c) x v = 1 := by
    rw [(l.hasFDerivAt.sub_const c).fderiv, hl]
  simp only [deriv, mul_one] at parts
  have bound := integral_mono left.neg ((i.div_const 2).add (d.const_mul (2 * R^2)))
    (fun x => strip_bound v (sm.differentiable one_ne_zero x) (bd x))
  simp only [Pi.add_apply, Pi.neg_apply, integral_neg, ← parts,
    integral_add (i.div_const 2) (d.const_mul (2 * R^2)), integral_div, integral_const_mul] at bound
  linarith only [bound]

/-- Control a real derivative by a single complex derivative, without
boundary terms. No relation between the two directions is required. -/
theorem integral_fderiv_sq_le_four_dbar (v w : E) (sm : ContDiff ℝ 2 ψ)
    (cp : HasCompactSupport ψ) :
    (∫ x, ‖fderiv ℝ ψ x v‖ ^ 2 ∂ν) ≤ 4 * ∫ x, ‖dbar v w ψ x‖ ^ 2 ∂ν := by
  have integ (s : ℂ) : Integrable (fun x => ‖dir v w s ψ x‖ ^ 2) ν := by
    have d := sm.continuous_fderiv (by norm_num)
    have h : Continuous (dir v w s ψ) :=
      continuous_const.mul ((d.clm_apply continuous_const).add
        (continuous_const.mul (d.clm_apply continuous_const)))
    refine (h.norm.pow 2).integrable_of_hasCompactSupport (sq_support ?_)
    refine cp.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ (isClosed_tsupport _))
    intro x hx
    by_contra off
    exact hx (by simp [dir, fderiv_of_notMem_tsupport ℝ off])
  have L := integ (-Complex.I)
  have B := integ Complex.I
  rw [← dz_eq] at L
  rw [← dbar_eq] at B
  have bound : (∫ x, ‖fderiv ℝ ψ x v‖ ^ 2 ∂ν) ≤
      ∫ x, 2 * (‖dz v w ψ x‖ ^ 2 + ‖dbar v w ψ x‖ ^ 2) ∂ν := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      ((L.add B).const_mul 2) (ae_of_all _ fun x => ?_)
    have eq : fderiv ℝ ψ x v = dz v w ψ x + dbar v w ψ x := by
      unfold dz dbar
      ring
    dsimp only
    rw [eq]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    nlinarith only [sq_nonneg (‖dz v w ψ x‖ - ‖dbar v w ψ x‖)]
  rw [integral_const_mul, integral_add L B, integral_dz_sq_eq_dbar_sq ν v w sm cp] at bound
  linarith only [bound]

end Directions

/-- The ∂̄ estimate for tests in a polydisc uses a single component.
The factor 4R in norm is independent of dimension and Haar normalization. -/
theorem dbar_test_poincare {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] (j : ι)
    {z : ι → ℂ} {R : ℝ} (hr : 0 < R) {ψ : (ι → ℂ) → ℂ}
    (sm : ContDiff ℝ ∞ ψ) (cp : HasCompactSupport ψ) (sub : tsupport ψ ⊆ Metric.ball z R) :
    (∫ x in Metric.ball z R, ‖ψ x‖ ^ 2 ∂ν) ≤
      (4 * R)^2 * ∫ x in Metric.ball z R, ‖dbar (X j) (Y j) ψ x‖ ^ 2 ∂ν := by
  let l : (ι → ℂ) →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.proj j)
  have axis : l (X j) = 1 := by simp [l, X]
  have strip (x : ι → ℂ) (hx : x ∈ tsupport ψ) : |l x - l z| ≤ R := by
    rw [← map_sub]
    have hd := Metric.mem_ball.mp (sub hx)
    rw [dist_eq_norm] at hd
    exact (Complex.abs_re_le_norm _).trans ((norm_le_pi_norm (x-z) j).trans hd.le)
  have P := test_poincare_strip ν (X j) l axis (l z) R (sm.of_le (by simp)) cp strip
  have D := integral_fderiv_sq_le_four_dbar ν (X j) (Y j) (sm.of_le (by simp)) cp
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball z R),
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball z R)]
  · have nn := pow_nonneg (mul_pos zero_lt_two hr).le 2
    exact P.trans ((mul_le_mul_of_nonneg_left D nn).trans_eq (by ring))
  · intro x hx
    simp [dbar, fderiv_of_notMem_tsupport ℝ (mt (@sub x) hx)]
  · intro x hx
    simp [image_eq_zero_of_notMem_tsupport (mt (@sub x) hx)]

end Kahler

