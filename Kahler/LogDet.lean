module

public import Kahler.DetDerivative
public import Kahler.ComplexHessian
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.NormNum

/-! # First and mixed derivatives of log det

Use the principal logarithm on the slit plane. For Hermitian positive
matrices this is the real logarithm of a positive determinant. Derivatives
are real, including when the matrix entries take values in ℂ.
-/
@[expose] public section
noncomputable section
namespace Kahler.MatrixCalculus
open Matrix Filter ComplexHessian
open scoped Matrix.Norms.Operator Topology

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {g : E → Matrix ι ι ℂ} {x : E} {n : WithTop ℕ∞}

theorem trace_dir (X Y : E) (c : ℂ) (hg : DifferentiableAt ℝ g x) :
    dir X Y c (fun y => (g y).trace) x = (direction X Y c g x).trace := by
  let tr := (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap
  have eq (v : E) : fderiv ℝ (fun y => (g y).trace) x v = (fderiv ℝ g x v).trace :=
    DFunLike.congr_fun (tr.hasFDerivAt.comp x hg.hasFDerivAt).fderiv v
  simp only [dir, eq, direction, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul]

omit [Fintype ι] in
theorem direction_entry (X Y : E) (c : ℂ) (hg : DifferentiableAt ℝ g x) (i j : ι) :
    direction X Y c g x i j = dir X Y c (fun y => g y i j) x := by
  simp only [dir, direction, entry_fderiv hg, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]

theorem direction_smul (X Y : E) (c : ℂ) {f : E → ℂ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    direction X Y c (fun y => f y • g y) x =
      dir X Y c f x • g x + f x • direction X Y c g x := by
  have H (v : E) : fderiv ℝ (fun y => f y • g y) x v =
      f x • fderiv ℝ g x v + fderiv ℝ f x v • g x :=
    DFunLike.congr_fun (hf.hasFDerivAt.smul hg.hasFDerivAt).fderiv v
  ext i j
  simp only [direction, dir, H, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

variable [DecidableEq ι]

theorem dir_det (X Y : E) (c : ℂ) (hg : ContDiffAt ℝ 1 g x) (hu : IsUnit (g x).det) :
    dir X Y c (fun y => (g y).det) x =
      (g x).det * ((g x)⁻¹ * direction X Y c g x).trace := by
  simp only [dir, det_fderiv hg hu, direction, mul_smul_comm, mul_add,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  ring

def logDet (g : E → Matrix ι ι ℂ) (x : E) := Complex.log (g x).det

theorem contDiff_logDet (hg : ContDiffAt ℝ n g x) (hu : (g x).det ∈ Complex.slitPlane) :
    ContDiffAt ℝ n (logDet g) x :=
  ((Complex.contDiffAt_log hu).restrict_scalars ℝ).comp x (contDiffAt_det hg)

theorem logDet_fderiv (hg : ContDiffAt ℝ 1 g x) (hu : (g x).det ∈ Complex.slitPlane) (v : E) :
    fderiv ℝ (logDet g) x v = ((g x)⁻¹ * fderiv ℝ g x v).trace := by
  have hd := (contDiffAt_det hg).differentiableAt one_ne_zero
  have h := (Complex.hasStrictFDerivAt_log_real hu).hasFDerivAt.comp x hd.hasFDerivAt
  have eq : fderiv ℝ (logDet g) x v = (g x).det⁻¹ * fderiv ℝ (fun y => (g y).det) x v :=
    DFunLike.congr_fun h.fderiv v
  have hn := Complex.slitPlane_ne_zero hu
  rw [eq, det_fderiv hg (isUnit_iff_ne_zero.mpr hn), inv_mul_cancel_left₀ hn]

theorem dir_logDet (X Y : E) (c : ℂ) (hg : ContDiffAt ℝ 1 g x)
    (hu : (g x).det ∈ Complex.slitPlane) :
    dir X Y c (logDet g) x = ((g x)⁻¹ * direction X Y c g x).trace := by
  simp only [dir, logDet_fderiv hg hu, direction, mul_smul_comm, mul_add,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]

/-- The Hessian term and the ordered product of the two first
variations. Only positivity at the base point is needed for metrics. -/
theorem mixed_logDet (X Y : E) (c : ℂ) (U V : E) (d : ℂ)
    (hg : ContDiffAt ℝ 2 g x) (hu : (g x).det ∈ Complex.slitPlane) :
    let W := (g x)⁻¹
    let A := direction X Y c g x
    let B := direction U V d g x
    let H := direction X Y c (direction U V d g) x
    dir X Y c (dir U V d (logDet g)) x = (W*H - W*A*W*B).trace := by
  dsimp only
  have hs := (contDiffAt_det hg).continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hu)
  have eq : dir U V d (logDet g) =ᶠ[𝓝 x]
      (fun y => ((g y)⁻¹ * direction U V d g y).trace) := by
    filter_upwards [hg.eventually (by simp), hs] with y hy hz
    exact dir_logDet U V d (hy.of_le (by norm_num)) hz
  have dg := hg.differentiableAt (by norm_num)
  have hunit := isUnit_iff_ne_zero.mpr (Complex.slitPlane_ne_zero hu)
  have hi := inverse_differentiableAt dg hunit
  have hd := (contDiff_direction U V d hg (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd' : dir X Y c (dir U V d (logDet g)) x =
      dir X Y c (fun y => ((g y)⁻¹ * direction U V d g y).trace) x := by
    rw [dir, dir, eq.fderiv_eq]
  rw [hd', trace_dir X Y c (hi.fun_mul hd), direction_mul X Y c hi hd,
    direction_inv X Y c dg hunit, neg_mul, neg_add_eq_sub]

end Kahler.MatrixCalculus
