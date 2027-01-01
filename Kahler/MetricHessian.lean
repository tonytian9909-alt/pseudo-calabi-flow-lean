module

public import Kahler.LogDet
public import Kahler.DiagonalVariation
import Mathlib.Tactic.NormNum

/-! # Local Kähler metrics from potentials

All matrix entries are differentiated in one fixed system of complex
directions. Positivity and diagonal form are only imposed at x.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexHessian
open Matrix MatrixCalculus Filter
open scoped Matrix.Norms.Operator Topology ComplexConjugate

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (X Y : ι → E) {x : E} {u : E → ℂ} {m n : WithTop ℕ∞}

/-- Matrix of the complex Hessian, in the same frame at all points. -/
def gram (u : E → ℂ) (x : E) : Matrix ι ι ℂ :=
  Matrix.of fun i j => metric X Y u i j x

/-- Equality on a neighbourhood suffices for both derivative slots. -/
theorem gram_congr {v : E → ℂ} (h : u =ᶠ[𝓝 x] v) :
    gram X Y u x = gram X Y v x := by
  ext i j : 1
  exact dz_congr _ _ (h.eventuallyEq_nhds.mono fun _ hy => dbar_congr _ _ hy)

theorem metric_add_const (U V : ι → E) (f : E → ℂ) (c : ℂ) (i j : ι) :
    metric U V (fun z => f z + c) i j = metric U V f i j := by
  have h : dbar (U j) (V j) (fun z => f z + c) = dbar (U j) (V j) f := by
    funext z
    simp only [dbar, fderiv_add_const]
  rw [metric, metric, h]

theorem gram_add_const (U V : ι → E) (f : E → ℂ) (c : ℂ) :
    gram U V (fun z => f z + c) = gram U V f := by
  funext z
  exact Matrix.ext fun i j => congrFun (metric_add_const U V f c i j) z

theorem gram_congr_const {g : E → ℂ} {c : ℂ}
    (h : u =ᶠ[𝓝 x] fun y => g y + c) : gram X Y u x = gram X Y g x :=
  (gram_congr X Y h).trans (congrFun (gram_add_const X Y g c) x)

variable [Fintype ι] {g : E → Matrix ι ι ℂ}

theorem contDiff_gram (hu : ContDiffAt ℝ n u x) (h : m+2 ≤ n) :
    ContDiffAt ℝ m (gram X Y u) x :=
  contDiffAt_entries.mpr (fun i j => contDiff_metric X Y hu h i j)

def zMat (k : ι) := direction (X k) (Y k) (-Complex.I) (ι := ι)
def barMat (k : ι) := direction (X k) (Y k) Complex.I (ι := ι)
def mixedMat (k : ι) (g : E → Matrix ι ι ℂ) := zMat X Y k (barMat X Y k g)

omit [Fintype ι] in
theorem zMat_entry (hg : DifferentiableAt ℝ g x) (k i j : ι) :
    zMat X Y k g x i j = dz (X k) (Y k) (fun y => g y i j) x := by
  rw [dz_eq]
  exact direction_entry _ _ _ hg i j

omit [Fintype ι] in
theorem barMat_entry (hg : DifferentiableAt ℝ g x) (k i j : ι) :
    barMat X Y k g x i j = dbar (X k) (Y k) (fun y => g y i j) x := by
  rw [dbar_eq]
  exact direction_entry _ _ _ hg i j

theorem mixedMat_entry (hg : ContDiffAt ℝ 2 g x) (k i j : ι) :
    mixedMat X Y k g x i j = metric X Y (fun y => g y i j) k k x := by
  have hb : ContDiffAt ℝ 1 (barMat X Y k g) x :=
    contDiff_direction _ _ _ hg (by norm_num)
  rw [mixedMat, zMat_entry X Y (hb.differentiableAt one_ne_zero), metric]
  apply dz_congr
  filter_upwards [hg.eventually (by simp)] with y hy
  exact barMat_entry X Y (hy.differentiableAt (by norm_num)) k i j

theorem zMat_gram (hu : ContDiffAt ℝ 3 u x) (k i j : ι) :
    zMat X Y k (gram X Y u) x i j = third X Y u x k i j :=
  zMat_entry X Y ((contDiff_gram X Y hu (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    k i j

theorem barMat_gram (hu : ContDiffAt ℝ 3 u x) (hr : ∀ y, conj (u y) = u y) (k : ι) :
    barMat X Y k (gram X Y u) x = (zMat X Y k (gram X Y u) x)ᴴ := by
  have hg := (contDiff_gram X Y hu (m := 1) (by norm_num)).differentiableAt one_ne_zero
  ext i j : 1
  rw [Matrix.conjTranspose_apply, Complex.star_def, zMat_gram X Y hu, conj_third X Y hu hr,
    barMat_entry X Y hg]
  rfl

theorem mixedMat_gram (hu : ContDiffAt ℝ 4 u x) (k i : ι) :
    (mixedMat X Y k (gram X Y u) x i i).re = fourth X Y u x k i :=
  congrArg Complex.re (mixedMat_entry X Y (contDiff_gram X Y hu (by norm_num)) k i i)

variable [DecidableEq ι] {a : ι → ℝ}

theorem gram_slit (ha : ∀ i, 0 < a i) (hg : gram X Y u x = weights a) :
    (gram X Y u x).det ∈ Complex.slitPlane :=
  hg.symm ▸ det_slitPlane ha

/-- Diagonal mixed Hessian of log det in a diagonalizing frame. -/
theorem logDet_gram (hu : ContDiffAt ℝ 4 u x) (hr : ∀ y, conj (u y) = u y)
    (ha : ∀ i, 0 < a i) (hg : gram X Y u x = weights a) (k : ι) :
    (metric X Y (logDet (gram X Y u)) k k x).re =
      ∑ i, (a i)⁻¹ * (fourth X Y u x k i - ∑ j, (a j)⁻¹ * ‖third X Y u x k i j‖^2) := by
  have h := mixed_logDet (X k) (Y k) (-Complex.I) (X k) (Y k) Complex.I
    (contDiff_gram X Y hu (by norm_num)) (gram_slit X Y ha hg)
  have h₃ := hu.of_le (show (3 : WithTop ℕ∞) ≤ 4 by norm_num)
  rw [metric, dz_eq, dbar_eq, h]
  change ((gram X Y u x)⁻¹ * mixedMat X Y k (gram X Y u) x -
    (gram X Y u x)⁻¹ * zMat X Y k (gram X Y u) x * (gram X Y u x)⁻¹ *
      barMat X Y k (gram X Y u) x).trace.re = _
  rw [barMat_gram X Y h₃ hr, hg, weights_inv ha, mixed_logdet_diag]
  simp only [mixedMat_gram X Y hu, zMat_gram X Y h₃]

/-- Differentiate before taking the diagonal. Both Hermitian squares
are retained, including off-diagonal first derivatives. -/
theorem inverse_gram (hu : ContDiffAt ℝ 4 u x) (hr : ∀ y, conj (u y) = u y)
    (ha : ∀ i, 0 < a i) (hg : gram X Y u x = weights a) (k i : ι) :
    (mixedMat X Y k (fun y => (gram X Y u y)⁻¹) x i i).re =
      -(a i)⁻¹^2 * fourth X Y u x k i +
        ∑ j, (a i)⁻¹^2 * (a j)⁻¹ * (‖third X Y u x k i j‖^2 + ‖third X Y u x k j i‖^2) := by
  have h₃ := hu.of_le (show (3 : WithTop ℕ∞) ≤ 4 by norm_num)
  have h := mixed_inverse (X k) (Y k) (-Complex.I) (X k) (Y k) Complex.I
    (contDiff_gram X Y hu (by norm_num))
    (isUnit_iff_ne_zero.mpr (Complex.slitPlane_ne_zero (gram_slit X Y ha hg)))
  have hb := barMat_gram X Y h₃ hr k
  unfold barMat zMat at hb
  unfold mixedMat zMat barMat
  rw [h, hb, hg, weights_inv ha, mixed_inv_diag]
  simp only [← zMat_gram X Y h₃, ← mixedMat_gram X Y hu]
  rfl

end Kahler.ComplexHessian
