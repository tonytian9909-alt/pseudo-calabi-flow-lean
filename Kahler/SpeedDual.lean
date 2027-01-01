module

public import Kahler.ChartSpeed
public import Kahler.CoverResolvent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The real differential and the complex gradient

The squared real speed uses twice the Hermitian form. The norm of
the real differential is therefore √2 times the length of ∂f. The
inverse metric supplies an attaining velocity even at a critical point.
-/
@[expose] public section
namespace Kahler
open Matrix ComplexHessian
open PotentialChart (complexify)
open ScalarHessian (grad)
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace ComplexCoordinates

/-- The real differential is twice the real part of the complex pairing. -/
theorem fderiv_real_apply {f : (ι → ℂ) → ℝ} {y : ι → ℂ}
    (hf : DifferentiableAt ℝ f y) (v : ι → ℂ) :
    fderiv ℝ f y v = 2 * (v ⬝ᵥ grad X Y (complexify f) y).re := by
  have d : fderiv ℝ (complexify f) y = Complex.ofRealCLM.comp (fderiv ℝ f y) :=
    (Complex.ofRealCLM.hasFDerivAt.comp y hf.hasFDerivAt).fderiv
  have split (i : ι) : v i • X i = (v i).re • X i + (v i).im • Y i := by
    rw [Y_eq, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
  conv_lhs => rw [expand v]
  rw [map_sum, dotProduct, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [split, map_add, map_smul, map_smul, grad, dz, d]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul,
    Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.sub_re,
    Complex.sub_im, Complex.I_re, Complex.I_mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

end ComplexCoordinates

namespace MatrixCalculus

/-- The conjugation is on the right of the metric for real velocities. -/
theorem velocity_dual {G : Matrix ι ι ℂ} (hg : G.PosDef) (p : ι → ℂ) :
    ∃ w, G *ᵥ star w = p ∧ w ⬝ᵥ p = (MixedGradient.tensor p * G⁻¹).trace := by
  refine ⟨star (G⁻¹ *ᵥ p), ?_, ?_⟩
  · rw [star_star, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg.det_pos.ne'),
      one_mulVec]
  change _ = (vecMulVec p (star p) * G⁻¹).trace
  rw [star_mulVec, hg.inv.isHermitian.eq, vecMulVec_mul, trace_vecMulVec, dotProduct_comm]

/-- The metric convention on (0,1)-forms used for both chart gradients
and the data of the weighted ∂̄ estimate. -/
noncomputable def dbarSquare (G : Matrix ι ι ℂ) (p : ι → ℂ) : ℝ :=
  (MixedGradient.tensor (star p) * G⁻¹).trace.re

theorem tensor_trace_nonneg {G : Matrix ι ι ℂ} (hg : G.PosDef) (p : ι → ℂ) :
    0 ≤ (MixedGradient.tensor p * G⁻¹).trace.re := by
  obtain ⟨w, hw, pair⟩ := velocity_dual hg p
  rw [← pair, ← hw]
  simpa only [star_star] using
    (Complex.nonneg_iff.mp (hg.posSemidef.dotProduct_mulVec_nonneg (star w))).1

omit [DecidableEq ι] in
theorem velocity_cauchy {G : Matrix ι ι ℂ} (hg : G.PosDef) (v w : ι → ℂ) :
    (v ⬝ᵥ G *ᵥ star w).re ^ 2 ≤ (v ⬝ᵥ G *ᵥ star v).re * (w ⬝ᵥ G *ᵥ star w).re := by
  have h := (Complex.le_def.mp (hg.star_dotProduct_mulVec_mul_le (star v) (star w))).1
  have im := (Complex.nonneg_iff.mp (hg.posSemidef.dotProduct_mulVec_nonneg (star v))).2
  rw [star_star] at im
  rw [star_star, star_star, Complex.star_def, Complex.mul_re, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, ← im, zero_mul, sub_zero] at h
  linarith only [h, sq_nonneg (v ⬝ᵥ G *ᵥ star w).im]

end MatrixCalculus

namespace ComplexCover.Potential
open MatrixCalculus ComplexCoordinates
variable {κ X : Type*} [TopologicalSpace X] {a : ComplexCover ι κ X}
  (k : a.Potential) {f : X → ℝ} {x : X} {L : ℝ}
  {i : κ} {y : ι → ℂ} {F : (ι → ℂ) → ℝ}

/-- Squared dual norm of a (0,1)-covector. Conjugating its coefficients
puts the rank-one tensor in the same convention as the metric. -/
noncomputable def dbarNormSq (i : κ) (y p : ι → ℂ) : ℝ :=
  dbarSquare (k.metric i y) p

theorem dbarNormSq_nonneg (hy : y ∈ (a.e i).source) (p : ι → ℂ) :
    0 ≤ k.dbarNormSq i y p :=
  tensor_trace_nonneg (k.positive _ _ hy) _

/-- Squared norm of ∂F for a real observable given only in this chart. -/
noncomputable def localGradientSq (F : (ι → ℂ) → ℝ) (i : κ) (y : ι → ℂ) : ℝ :=
  (MixedGradient.tensor (grad ComplexCoordinates.X Y (complexify F) y) * (k.metric i y)⁻¹).trace.re

theorem localGradientSq_eq_chartNormSq (f : X → ℝ) (i : κ) (y : ι → ℂ) :
    k.localGradientSq (f ∘ a.e i) i y = (k.chartNormSq f i y).re := rfl

theorem localGradientSq_nonneg (hy : y ∈ (a.e i).source) (F : (ι → ℂ) → ℝ) :
    0 ≤ k.localGradientSq F i y :=
  tensor_trace_nonneg (k.positive _ _ hy) _

/-- For real F the ∂̄ and ∂ norms agree, also in a non-diagonal chart. -/
theorem dbarNormSq_eq_localGradientSq (i : κ) (hd : DifferentiableAt ℝ F y) :
    k.dbarNormSq i y (fun j => dbar (ComplexCoordinates.X j) (Y j) (complexify F) y) =
      k.localGradientSq F i y := by
  have dc : DifferentiableAt ℝ (complexify F) y :=
    Complex.ofRealCLM.differentiableAt.comp y hd
  have eq : (fun j => dbar (ComplexCoordinates.X j) (Y j) (complexify F) y) =
      star (grad ComplexCoordinates.X Y (complexify F) y) :=
    funext fun _ => ScalarHessian.dbar_real _ _ dc
      (Filter.Eventually.of_forall fun _ => Complex.conj_ofReal _)
  rw [eq, dbarNormSq, dbarSquare, star_star]
  rfl

/-- The maximizing velocity depends only on the first derivative at y. -/
theorem exists_gradient_velocity_at (hy : y ∈ (a.e i).source) (hd : DifferentiableAt ℝ F y) :
    ∃ w, k.speed i y w = Real.sqrt 2 * Real.sqrt (k.localGradientSq F i y) ∧
      fderiv ℝ F y w = k.speed i y w ^ 2 ∧
      ∀ v, |fderiv ℝ F y v| ≤ k.speed i y w * k.speed i y v := by
  have hg : (k.metric i y).PosDef := k.positive i y hy
  obtain ⟨w, hw, pair⟩ := velocity_dual hg (grad ComplexCoordinates.X Y (complexify F) y)
  refine ⟨w, ?_, ?_, fun v => ?_⟩
  · rw [speed, hw, pair, Real.sqrt_mul zero_le_two]
    rfl
  · rw [fderiv_real_apply hd, k.speed_sq hy, hw]
  rw [fderiv_real_apply hd, ← hw]
  refine (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (k.speed_nonneg _ _ _) (k.speed_nonneg _ _ _))).mp ?_
  rw [sq_abs, mul_pow, mul_pow, k.speed_sq hy, k.speed_sq hy]
  linarith only [velocity_cauchy hg v w]

theorem speed_bound_iff_at (hy : y ∈ (a.e i).source) (hd : DifferentiableAt ℝ F y) (hl : 0 ≤ L) :
    (∀ v, |fderiv ℝ F y v| ≤ L * k.speed i y v) ↔
      Real.sqrt 2 * Real.sqrt (k.localGradientSq F i y) ≤ L := by
  obtain ⟨w, eq, val, cmp⟩ := k.exists_gradient_velocity_at hy hd
  rw [← eq]
  constructor
  · intro h
    have at_w := h w
    rw [val, abs_of_nonneg (sq_nonneg _), sq] at at_w
    rcases (k.speed_nonneg i y w).eq_or_lt with hz | hp
    · exact hz.symm.trans_le hl
    exact le_of_mul_le_mul_right at_w hp
  exact fun h v => (cmp v).trans (mul_le_mul_of_nonneg_right h (k.speed_nonneg _ _ _))

/-- Squaring the sharp real dual estimate gives the factor 1/2 for ∂F. -/
theorem localGradientSq_le_of_speed (hy : y ∈ (a.e i).source)
    (hd : DifferentiableAt ℝ F y) (hl : 0 ≤ L)
    (bound : ∀ v, |fderiv ℝ F y v| ≤ L * k.speed i y v) :
    k.localGradientSq F i y ≤ L^2 / 2 := by
  have h := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    ((k.speed_bound_iff_at hy hd hl).mp bound) 2
  rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (k.localGradientSq_nonneg hy F)] at h
  linarith only [h]

omit [DecidableEq ι] in
private theorem differentiable_in_chart (hf : a.Twice f) (hy : y ∈ (a.e i).source) :
    DifferentiableAt ℝ (f ∘ a.e i) y :=
  ((hf i).contDiffAt ((a.e i).open_source.mem_nhds hy)).differentiableAt (by norm_num)

/-- A real velocity realizing the norm of the differential, in the selected chart. -/
theorem exists_gradient_velocity (hf : a.Twice f) (x : X) :
    ∃ w, k.speed (a.index x) (a.point x) w = Real.sqrt 2 * k.length f x ∧
      fderiv ℝ (f ∘ a.e (a.index x)) (a.point x) w = k.speed (a.index x) (a.point x) w ^ 2 ∧
      ∀ v, |fderiv ℝ (f ∘ a.e (a.index x)) (a.point x) v| ≤
        k.speed (a.index x) (a.point x) w * k.speed (a.index x) (a.point x) v :=
  k.exists_gradient_velocity_at (a.point_mem x) (differentiable_in_chart hf (a.point_mem x))

theorem speed_bound_iff (hf : a.Twice f) (x : X) (hl : 0 ≤ L) :
    (∀ v, |fderiv ℝ (f ∘ a.e (a.index x)) (a.point x) v| ≤
      L * k.speed (a.index x) (a.point x) v) ↔ Real.sqrt 2 * k.length f x ≤ L :=
  k.speed_bound_iff_at (a.point_mem x) (differentiable_in_chart hf (a.point_mem x)) hl

theorem length_le_of_speed (hf : a.Twice f) (hl : 0 ≤ L)
    (bound : ∀ v, |fderiv ℝ (f ∘ a.e (a.index x)) (a.point x) v| ≤
      L * k.speed (a.index x) (a.point x) v) : k.length f x ≤ L :=
  (le_mul_of_one_le_left (k.length_nonneg _ _) (Real.one_le_sqrt.mpr one_le_two)).trans
    ((k.speed_bound_iff hf x hl).mp bound)

theorem apply_le_length (hf : a.Twice f) (x : X) (v : ι → ℂ) :
    |fderiv ℝ (f ∘ a.e (a.index x)) (a.point x) v| ≤
      (2 * k.length f x) * k.speed (a.index x) (a.point x) v := by
  have hn := k.length_nonneg f x
  exact (k.speed_bound_iff hf x (mul_nonneg zero_le_two hn)).mpr
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩) hn) v

end ComplexCover.Potential
end Kahler
