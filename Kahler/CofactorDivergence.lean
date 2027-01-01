module

public import Kahler.MetricHessian
public import Kahler.ScalarHessian
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Divergence-free cofactor fields

Work with fixed real coordinate directions in a chart. For the complex
Hessian take c = −i. The contraction index is the column index of the
inverse, since the row of g is the holomorphic index. All derivatives
use the real Fréchet differential. Invertibility is needed only at the
point of evaluation.
-/
@[expose] public section
noncomputable section
namespace Kahler.MatrixCalculus
open Matrix ComplexHessian
open scoped Matrix.Norms.Operator

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {x : E} {g h : E → Matrix ι ι ℂ}

/-- Switching the derivative index and the first matrix index turns
a triple matrix product into a trace times a matrix entry. The matrices
need not be diagonal or Hermitian. -/
theorem contract_symmetric {𝕜 : Type*} [CommSemiring 𝕜] {D : ι → Matrix ι ι 𝕜}
    (hs : ∀ i k l, D i k l = D k i l) (A B : Matrix ι ι 𝕜) (j : ι) :
    (∑ i, (A * D i * B) j i) = ∑ i, (B * D i).trace * A j i := by
  simp_rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.trace_mul_comm B, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp_rw [hs i k]

variable [DecidableEq ι]

/-- The cofactor density in inverse-index order. -/
def cofactor (g : E → Matrix ι ι ℂ) (x : E) : Matrix ι ι ℂ :=
  (g x).det • (g x)⁻¹

theorem cofactor_differentiableAt (hg : ContDiffAt ℝ 1 g x) (hu : IsUnit (g x).det) :
    DifferentiableAt ℝ (cofactor g) x :=
  ((contDiffAt_det hg).differentiableAt one_ne_zero).fun_smul
    (inverse_differentiableAt (hg.differentiableAt one_ne_zero) hu)

theorem direction_cofactor (X Y : E) (c : ℂ) (hg : ContDiffAt ℝ 1 g x)
    (hu : IsUnit (g x).det) :
    let W := (g x)⁻¹
    let D := direction X Y c g x
    direction X Y c (cofactor g) x = (g x).det • ((W*D).trace • W - W*D*W) := by
  have dg := hg.differentiableAt one_ne_zero
  unfold cofactor
  rw [direction_smul X Y c ((contDiffAt_det hg).differentiableAt one_ne_zero)
    (inverse_differentiableAt dg hu), dir_det _ _ _ hg hu, direction_inv _ _ _ dg hu]
  simp only [smul_smul, smul_neg, smul_add, sub_eq_add_neg]

variable (X Y : ι → E) (c : ℂ)

/-- Kähler symmetry in the first index implies the cofactor density
is divergence-free. To use antiholomorphic directions, transpose the
metric and swap its symmetry accordingly. -/
theorem cofactor_divergence (hg : ContDiffAt ℝ 1 g x) (hu : IsUnit (g x).det)
    (hs : ∀ i k l, direction (X i) (Y i) c g x k l = direction (X k) (Y k) c g x i l)
    (j : ι) :
    (∑ i, direction (X i) (Y i) c (cofactor g) x j i) = 0 := by
  simp only [direction_cofactor _ _ _ hg hu, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [contract_symmetric (D := fun i => direction (X i) (Y i) c g x) hs, sub_self, mul_zero]

/-- First variation of the cofactor with background h. -/
def mixedCofactor (g h : E → Matrix ι ι ℂ) (x : E) : Matrix ι ι ℂ :=
  let W := (g x)⁻¹
  (g x).det • ((W * h x).trace • W - W * h x * W)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Factoring out the ordinary cofactor isolates the derivative of W h. -/
theorem mixedCofactor_eq (g h : E → Matrix ι ι ℂ) :
    mixedCofactor g h = fun y =>
      ((g y)⁻¹ * h y).trace • cofactor g y - ((g y)⁻¹ * h y) * cofactor g y := by
  funext y
  simp only [cofactor, mixedCofactor, smul_sub, mul_smul_comm]
  rw [smul_comm]

omit [DecidableEq ι] in
private theorem trace_differentiableAt (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y => (g y).trace) x :=
  ((Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap.differentiableAt).comp x hg

theorem mixedCofactor_differentiableAt (hg : ContDiffAt ℝ 1 g x)
    (hh : DifferentiableAt ℝ h x) (hu : IsUnit (g x).det) :
    DifferentiableAt ℝ (mixedCofactor g h) x := by
  rw [mixedCofactor_eq]
  have hd := (inverse_differentiableAt (hg.differentiableAt one_ne_zero) hu).fun_mul hh
  have hc := cofactor_differentiableAt hg hu
  exact ((trace_differentiableAt hd).fun_smul hc).fun_sub (hd.fun_mul hc)

omit [DecidableEq ι] in
/-- The residual ∂h − (∂g) W h is symmetric in derivative and row,
although in general ∂(W h) itself need not be. -/
private theorem residual_symm {D F : ι → Matrix ι ι ℂ}
    (hs : ∀ i k l, D i k l = D k i l) (ht : ∀ i k l, F i k l = F k i l)
    (A : Matrix ι ι ℂ) (i k l : ι) :
    (F i - D i * A) k l = (F k - D k * A) i l := by
  simp only [Matrix.sub_apply, Matrix.mul_apply, hs i k, ht i k]

omit [DecidableEq ι] in
private theorem contract_zero {D : ι → Matrix ι ι ℂ}
    (hD : ∀ k, (∑ i, D i k i) = 0) (A : Matrix ι ι ℂ) (j : ι) :
    (∑ i, (A * D i) j i) = 0 := by
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hD, mul_zero, Finset.sum_const_zero]

/-- Divergence of the mixed cofactor vanishes if g and h both have the
Kähler symmetry. The background h need not be invertible or constant. -/
theorem mixedCofactor_divergence (hg : ContDiffAt ℝ 1 g x) (hh : DifferentiableAt ℝ h x)
    (hu : IsUnit (g x).det)
    (hs : ∀ i k l, direction (X i) (Y i) c g x k l = direction (X k) (Y k) c g x i l)
    (ht : ∀ i k l, direction (X i) (Y i) c h x k l = direction (X k) (Y k) c h x i l)
    (j : ι) :
    (∑ i, direction (X i) (Y i) c (mixedCofactor g h) x j i) = 0 := by
  let D (i : ι) (f : E → Matrix ι ι ℂ) := direction (X i) (Y i) c f x
  let W := (g x)⁻¹
  let A (y : E) := (g y)⁻¹ * h y
  let N (i : ι) := D i h - D i g * A x
  have hN : ∀ i k l, N i k l = N k i l :=
    residual_symm (D := fun i => D i g) (F := fun i => D i h) hs ht (A x)
  have dg := hg.differentiableAt one_ne_zero
  have di := inverse_differentiableAt dg hu
  have da : DifferentiableAt ℝ A x := di.fun_mul hh
  have dc := cofactor_differentiableAt hg hu
  have dA (i : ι) : D i A = W * N i := by
    unfold N D A W
    rw [direction_mul _ _ _ di hh, direction_inv _ _ _ dg hu]
    rw [mul_sub]
    simp only [neg_mul, mul_assoc, sub_eq_add_neg, add_comm]
  have step (i : ι) :
      D i (mixedCofactor g h) =
        (g x).det • ((W * N i).trace • W - W * N i * W) +
        (A x).trace • D i (cofactor g) - A x * D i (cofactor g) := by
    rw [mixedCofactor_eq]
    unfold D
    rw [direction_sub _ _ _ ((trace_differentiableAt da).fun_smul dc) (da.fun_mul dc),
      direction_smul _ _ _ (trace_differentiableAt da) dc, trace_dir _ _ _ da,
      direction_mul _ _ _ da dc]
    change (D i A).trace • cofactor g x + _ - (D i A * cofactor g x + _) = _
    rw [dA i]
    change _ • ((g x).det • W) + _ - (_ * ((g x).det • W) + _) = _
    rw [smul_comm, mul_smul_comm, smul_sub]
    abel
  have hz : ∀ k, (∑ i, D i (cofactor g) k i) = 0 := cofactor_divergence X Y c hg hu hs
  change (∑ i, D i (mixedCofactor g h) j i) = 0
  simp only [step, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [contract_symmetric hN,
    contract_zero (D := fun i => D i (cofactor g)) hz, hz]
  simp

end Kahler.MatrixCalculus

namespace Kahler.ComplexHessian
open Matrix MatrixCalculus
open scoped Matrix.Norms.Operator

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  (X Y : ι → E) {x : E} {u v f : E → ℂ}

/-- For a matrix density C with vanishing row divergence, its contraction
with the complex Hessian of f is a divergence. No measure is fixed here. -/
theorem divergence_hessian {C : E → Matrix ι ι ℂ}
    (hc : DifferentiableAt ℝ C x)
    (hz : ∀ j, (∑ i, dz (X i) (Y i) (fun y => C y j i) x) = 0)
    (hf : ContDiffAt ℝ 2 f x) :
    (∑ j, ∑ i, dz (X i) (Y i) (fun y => C y j i * dbar (X j) (Y j) f y) x) =
      (C x * gram X Y f x).trace := by
  unfold Matrix.trace
  refine Finset.sum_congr rfl fun j _ => ?_
  have hb := (contDiff_dbar (X j) (Y j) hf (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have he (i : ι) : DifferentiableAt ℝ (fun y => C y j i) x :=
    (entry (𝕜 := ℂ) j i).differentiableAt.comp x hc
  have hp (i : ι) :
      dz (X i) (Y i) (fun y => C y j i * dbar (X j) (Y j) f y) x =
        C x j i * gram X Y f x i j + dbar (X j) (Y j) f x *
          dz (X i) (Y i) (fun y => C y j i) x := by
    change _ = C x j i * dz (X i) (Y i) (dbar (X j) (Y j) f) x + _
    rw [dz_eq]
    exact ScalarHessian.dir_mul _ _ _ (he i) hb
  simp only [hp, Finset.sum_add_distrib, ← Finset.mul_sum, hz, mul_zero, add_zero,
    Matrix.diag_apply, Matrix.mul_apply]

theorem zMat_gram_symm (hu : ContDiffAt ℝ 3 u x) (i k l : ι) :
    zMat X Y i (gram X Y u) x k l = zMat X Y k (gram X Y u) x i l := by
  rw [zMat_gram X Y hu, zMat_gram X Y hu, symm X Y hu]

variable [DecidableEq ι]

/-- The usual complex Monge–Ampère cofactor of a C³ potential. -/
theorem dz_cofactor (hu : ContDiffAt ℝ 3 u x) (hg : IsUnit (gram X Y u x).det) (j : ι) :
    (∑ i, dz (X i) (Y i) (fun y => cofactor (gram X Y u) y j i) x) = 0 := by
  have h := contDiff_gram X Y hu (m := 1) (by norm_num)
  simp_rw [← zMat_entry X Y (cofactor_differentiableAt h hg)]
  exact cofactor_divergence X Y (-Complex.I) h hg (zMat_gram_symm X Y hu) j

/-- The mixed cofactor of two C³ potentials, including a varying background. -/
theorem dz_mixedCofactor (hu : ContDiffAt ℝ 3 u x) (hv : ContDiffAt ℝ 3 v x)
    (hg : IsUnit (gram X Y u x).det) (j : ι) :
    (∑ i, dz (X i) (Y i) (fun y => mixedCofactor (gram X Y u) (gram X Y v) y j i) x) = 0 := by
  have h := contDiff_gram X Y hu (m := 1) (by norm_num)
  have k := (contDiff_gram X Y hv (m := 1) (by norm_num)).differentiableAt one_ne_zero
  simp_rw [← zMat_entry X Y (mixedCofactor_differentiableAt h k hg)]
  exact mixedCofactor_divergence X Y (-Complex.I) h k hg (zMat_gram_symm X Y hu)
    (zMat_gram_symm X Y hv) j

end Kahler.ComplexHessian
