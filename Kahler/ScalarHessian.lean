module

public import Kahler.ComplexHessian
public import Kahler.Wedge
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-! # Scalar complex Hessians and diagonal contractions

The directions are constant in one real chart. Our complex derivatives
include the factor 1/2. We only contract the Hessian at the base point,
so no derivatives of the diagonal weights or of a change of frame occur.
-/
@[expose] public section
noncomputable section
namespace Kahler.ScalarHessian
open ComplexHessian Filter
open scoped ComplexConjugate Topology RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {u v : E → ℂ}

section Direction
variable (X Y : E) (s : ℂ)

theorem dir_add (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    dir X Y s (fun y => u y + v y) x = dir X Y s u x + dir X Y s v x := by
  simp [dir, fderiv_fun_add hu hv]
  ring

theorem dir_linear (a b : ℂ) (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    dir X Y s (fun y => a * u y + b * v y) x = a * dir X Y s u x + b * dir X Y s v x := by
  rw [dir_add X Y s (hu.const_mul a) (hv.const_mul b)]
  simp [dir, fderiv_const_mul hu, fderiv_const_mul hv]
  ring

theorem dir_mul (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    dir X Y s (fun y => u y * v y) x = u x * dir X Y s v x + v x * dir X Y s u x := by
  simp [dir, fderiv_fun_mul hu hv]
  ring

theorem dir_exp (hu : DifferentiableAt ℝ u x) :
    dir X Y s (fun y => Complex.exp (u y)) x = Complex.exp (u x) * dir X Y s u x := by
  simp [dir, hu.hasFDerivAt.cexp.fderiv]
  ring

theorem dbar_real (hu : DifferentiableAt ℝ u x) (hr : ∀ᶠ y in 𝓝 x, conj (u y) = u y) :
    dbar X Y u x = conj (dz X Y u x) := by
  rw [conj_dz _ _ hu]
  exact dbar_congr X Y (EventuallyEq.symm hr)

end Direction

variable (X Y : ι → E)

private theorem dbar_diff (hu : ContDiffAt ℝ 2 u x) (i : ι) :
    DifferentiableAt ℝ (dbar (X i) (Y i) u) x :=
  (contDiff_dbar _ _ hu (m := 1) (by norm_num)).differentiableAt one_ne_zero

theorem metric_linear (a b : ℂ) (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) (i j : ι) :
    metric X Y (fun y => a * u y + b * v y) i j x =
      a * metric X Y u i j x + b * metric X Y v i j x := by
  have he : dbar (X j) (Y j) (fun y => a * u y + b * v y) =ᶠ[𝓝 x]
      fun y => a * dbar (X j) (Y j) u y + b * dbar (X j) (Y j) v y := by
    filter_upwards [hu.eventually (by simp), hv.eventually (by simp)] with y hy hz
    rw [dbar_eq]
    exact dir_linear _ _ _ a b (hy.differentiableAt (by norm_num))
      (hz.differentiableAt (by norm_num))
  unfold metric
  rw [dz_congr _ _ he, dz_eq]
  exact dir_linear _ _ _ _ _ (dbar_diff X Y hu j) (dbar_diff X Y hv j)

/-- The two cross terms retain their distinct complex indices. -/
theorem metric_mul (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) (i j : ι) :
    metric X Y (fun y => u y * v y) i j x =
      u x * metric X Y v i j x + v x * metric X Y u i j x +
      dz (X i) (Y i) u x * dbar (X j) (Y j) v x +
      dz (X i) (Y i) v x * dbar (X j) (Y j) u x := by
  have he : dbar (X j) (Y j) (fun y => u y * v y) =ᶠ[𝓝 x]
      fun y => u y * dbar (X j) (Y j) v y + v y * dbar (X j) (Y j) u y := by
    filter_upwards [hu.eventually (by simp), hv.eventually (by simp)] with y hy hz
    rw [dbar_eq]
    exact dir_mul _ _ _ (hy.differentiableAt (by norm_num)) (hz.differentiableAt (by norm_num))
  have du := hu.differentiableAt (by norm_num)
  have dv := hv.differentiableAt (by norm_num)
  have bu := dbar_diff X Y hu j
  have bv := dbar_diff X Y hv j
  unfold metric
  rw [dz_congr _ _ he, dz_eq, dir_add _ _ _ (du.fun_mul bv) (dv.fun_mul bu),
    dir_mul _ _ _ du bv, dir_mul _ _ _ dv bu]
  ring

theorem metric_exp (hu : ContDiffAt ℝ 2 u x) (i j : ι) :
    metric X Y (fun y => Complex.exp (u y)) i j x = Complex.exp (u x) *
      (metric X Y u i j x + dz (X i) (Y i) u x * dbar (X j) (Y j) u x) := by
  have he : dbar (X j) (Y j) (fun y => Complex.exp (u y)) =ᶠ[𝓝 x]
      fun y => Complex.exp (u y) * dbar (X j) (Y j) u y := by
    filter_upwards [hu.eventually (by simp)] with y hy
    rw [dbar_eq]
    exact dir_exp _ _ _ (hy.differentiableAt (by norm_num))
  have du := hu.differentiableAt (by norm_num)
  unfold metric
  rw [dz_congr _ _ he, dz_eq, dir_mul _ _ _ du.cexp (dbar_diff X Y hu j), dir_exp _ _ _ du]
  ring

theorem metric_exp_mul (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) (i j : ι) :
    metric X Y (fun y => Complex.exp (u y) * v y) i j x = Complex.exp (u x) *
      ((metric X Y u i j x + dz (X i) (Y i) u x * dbar (X j) (Y j) u x) * v x +
        metric X Y v i j x + dz (X i) (Y i) u x * dbar (X j) (Y j) v x +
        dz (X i) (Y i) v x * dbar (X j) (Y j) u x) := by
  have du := hu.differentiableAt (by norm_num)
  rw [metric_mul X Y hu.cexp hv, metric_exp X Y hu, dz_eq, dbar_eq,
    dir_exp _ _ _ du, dir_exp _ _ _ du]
  ring

/-- Components of ∂u, prior to raising an index. -/
def grad (u : E → ℂ) (x : E) (i : ι) := dz (X i) (Y i) u x

/-- Real diagonal of the mixed complex Hessian. -/
def diag (u : E → ℂ) (x : E) (i : ι) := (metric X Y u i i x).re

theorem grad_linear (a b : ℂ) (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (i : ι) : grad X Y (fun y => a * u y + b * v y) x i =
      a * grad X Y u x i + b * grad X Y v x i := by
  unfold grad
  rw [dz_eq]
  exact dir_linear _ _ _ _ _ hu hv

theorem grad_exp (hu : DifferentiableAt ℝ u x)
    (ru : ∀ᶠ y in 𝓝 x, conj (u y) = u y) (i : ι) :
    grad X Y (fun y => Complex.exp (u y)) x i =
      Real.exp (u x).re • grad X Y u x i := by
  rw [grad, grad, dz_eq, dir_exp _ _ _ hu, Complex.real_smul, Complex.ofReal_exp,
    Complex.conj_eq_iff_re.mp ru.self_of_nhds]

theorem grad_exp_mul (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (i : ι) : grad X Y (fun y => Complex.exp (u y) * v y) x i =
      Complex.exp (u x) * (v x * grad X Y u x i + grad X Y v x i) := by
  unfold grad
  rw [dz_eq, dir_mul _ _ _ hu.cexp hv, dir_exp _ _ _ hu]
  ring

theorem diag_linear (a b : ℝ) (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) (i : ι) :
    diag X Y (fun y => (a:ℂ) * u y + (b:ℂ) * v y) x i =
      a * diag X Y u x i + b * diag X Y v x i := by
  unfold diag
  rw [metric_linear X Y _ _ hu hv, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]

private theorem cross (z t : ℂ) : (z * conj t).re = ⟪z, t⟫ := by
  rw [← real_inner_comm, Complex.inner]

theorem diag_exp (hu : ContDiffAt ℝ 2 u x)
    (ru : ∀ᶠ y in 𝓝 x, conj (u y) = u y) (i : ι) :
    diag X Y (fun y => Complex.exp (u y)) x i = Real.exp (u x).re *
      (diag X Y u x i + ⟪grad X Y u x i, grad X Y u x i⟫) := by
  unfold diag grad
  rw [metric_exp X Y hu, dbar_real _ _ (hu.differentiableAt (by norm_num)) ru,
    ← Complex.conj_eq_iff_re.mp ru.self_of_nhds, ← Complex.ofReal_exp,
    Complex.re_ofReal_mul, Complex.ofReal_re, Complex.add_re, cross]

theorem diag_mul (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (ru : ∀ᶠ y in 𝓝 x, conj (u y) = u y) (rv : ∀ᶠ y in 𝓝 x, conj (v y) = v y) (i : ι) :
    diag X Y (fun y => u y * v y) x i =
      (u x).re * diag X Y v x i + (v x).re * diag X Y u x i +
        2 * ⟪grad X Y u x i, grad X Y v x i⟫ := by
  unfold diag grad
  rw [metric_mul X Y hu hv, dbar_real _ _ (hu.differentiableAt (by norm_num)) ru,
    dbar_real _ _ (hv.differentiableAt (by norm_num)) rv,
    ← Complex.conj_eq_iff_re.mp ru.self_of_nhds, ← Complex.conj_eq_iff_re.mp rv.self_of_nhds]
  simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, cross]
  rw [real_inner_comm (dz (X i) (Y i) u x) (dz (X i) (Y i) v x)]
  ring

/-- For real functions the complex cross terms give twice the real
inner product of the two ∂ components. Reality is only needed locally. -/
theorem diag_exp_mul (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (ru : ∀ᶠ y in 𝓝 x, conj (u y) = u y) (rv : ∀ᶠ y in 𝓝 x, conj (v y) = v y) (i : ι) :
    diag X Y (fun y => Complex.exp (u y) * v y) x i = Real.exp (u x).re *
      ((diag X Y u x i + ⟪grad X Y u x i, grad X Y u x i⟫) * (v x).re +
        diag X Y v x i + 2 * ⟪grad X Y u x i, grad X Y v x i⟫) := by
  unfold diag grad
  rw [metric_exp_mul X Y hu hv, dbar_real _ _ (hu.differentiableAt (by norm_num)) ru,
    dbar_real _ _ (hv.differentiableAt (by norm_num)) rv,
    ← Complex.conj_eq_iff_re.mp ru.self_of_nhds, ← Complex.conj_eq_iff_re.mp rv.self_of_nhds,
    ← Complex.ofReal_exp]
  simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.re_mul_ofReal, Complex.ofReal_re, cross]
  rw [real_inner_comm (dz (X i) (Y i) u x) (dz (X i) (Y i) v x)]
  ring

variable [Fintype ι] (w : ι → ℝ)

/-- Trace of ∂∂̄ with diagonal inverse metric w at x. For real u the
diagonal entries are real by `ComplexHessian.conj_dz_dbar`. -/
def lap (u : E → ℂ) (x : E) := ∑ i, w i * diag X Y u x i

theorem lap_linear (a b : ℝ) (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    lap X Y w (fun y => (a:ℂ) * u y + (b:ℂ) * v y) x =
      a * lap X Y w u x + b * lap X Y w v x := by
  simp only [lap, diag_linear X Y _ _ hu hv, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- With background metric I and moving metric diag(a), tracing the
Hessian of the potential gives n minus the trace of the inverse metric. -/
theorem lap_potential {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    (h : ∀ i, diag X Y u x i = a i - 1) :
    lap X Y (fun i => (a i)⁻¹) u x =
      (Fintype.card ι : ℝ) - Wedge.trace (fun i => (a i)⁻¹) := by
  simp only [lap, Wedge.trace, h, mul_sub, mul_one, inv_mul_cancel₀ (ha _).ne',
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem lap_exp (hu : ContDiffAt ℝ 2 u x) (ru : ∀ᶠ y in 𝓝 x, conj (u y) = u y) :
    lap X Y w (fun y => Complex.exp (u y)) x = Real.exp (u x).re *
      (lap X Y w u x + Wedge.metric w (grad X Y u x) (grad X Y u x)) := by
  simp only [lap, diag_exp X Y hu ru, Wedge.metric, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem lap_mul (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (ru : ∀ᶠ y in 𝓝 x, conj (u y) = u y) (rv : ∀ᶠ y in 𝓝 x, conj (v y) = v y) :
    lap X Y w (fun y => u y * v y) x =
      (u x).re * lap X Y w v x + (v x).re * lap X Y w u x +
        2 * Wedge.metric w (grad X Y u x) (grad X Y v x) := by
  simp only [lap, diag_mul X Y hu hv ru rv, Wedge.metric, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Weighted product formula in the original frame. In particular, the
weights can be the reciprocals of the moving metric eigenvalues. The
identity itself does not require their positivity. -/
theorem lap_exp_mul (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (ru : ∀ᶠ y in 𝓝 x, conj (u y) = u y) (rv : ∀ᶠ y in 𝓝 x, conj (v y) = v y) :
    lap X Y w (fun y => Complex.exp (u y) * v y) x = Real.exp (u x).re *
      ((lap X Y w u x + Wedge.metric w (grad X Y u x) (grad X Y u x)) * (v x).re +
        lap X Y w v x + 2 * Wedge.metric w (grad X Y u x) (grad X Y v x)) := by
  simp only [lap, diag_exp_mul X Y hu hv ru rv, Wedge.metric, ← Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end Kahler.ScalarHessian
