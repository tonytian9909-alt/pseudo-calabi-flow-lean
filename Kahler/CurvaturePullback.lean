module

public import Kahler.ThirdPullback
public import Kahler.TraceVariation
import Mathlib.Tactic.NormNum

/-! # Mixed derivatives of a metric in normal coordinates

Under a holomorphic congruence the first derivatives of the pulled-back
matrix vanish at a normal point. Eliminating these terms in the mixed
derivative subtracts the term `Z * P * Zᴴ`. No derivative of the
choice of coordinates with respect to the centre is used.
-/
@[expose] public section
namespace Kahler
open Matrix MatrixCalculus ComplexHessian Filter
open scoped Matrix.Norms.Operator ComplexConjugate Topology

variable {ι : Type*} [Fintype ι]

namespace ComplexHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (U V : ι → E)
  {A P H : E → Matrix ι ι ℂ} {x : E} (k : ι)

omit [Fintype ι] in
theorem mixedMat_congr (h : A =ᶠ[𝓝 x] P) :
    mixedMat U V k A x = mixedMat U V k P x :=
  direction_congr _ _ _ (h.eventuallyEq_nhds.mono fun _ hy => direction_congr _ _ _ hy)

theorem zMat_adjoint (h : ContDiffAt ℝ 1 A x) :
    zMat U V k (fun y => (A y)ᴴ) x = (barMat U V k A x)ᴴ := by
  ext i j : 1
  rw [zMat_entry U V ((contDiffAt_adjoint h).differentiableAt one_ne_zero),
    conjTranspose_apply, Complex.star_def, barMat_entry U V (h.differentiableAt one_ne_zero)]
  exact (conj_dbar _ _ ((contDiffAt_entries.mp h j i).differentiableAt one_ne_zero)).symm

theorem barMat_adjoint (h : ContDiffAt ℝ 1 A x) :
    barMat U V k (fun y => (A y)ᴴ) x = (zMat U V k A x)ᴴ := by
  ext i j : 1
  rw [barMat_entry U V ((contDiffAt_adjoint h).differentiableAt one_ne_zero),
    conjTranspose_apply, Complex.star_def, zMat_entry U V (h.differentiableAt one_ne_zero)]
  exact (conj_dz _ _ ((contDiffAt_entries.mp h j i).differentiableAt one_ne_zero)).symm

theorem mixedMat_adjoint (h : ContDiffAt ℝ 2 A x) :
    mixedMat U V k (fun y => (A y)ᴴ) x = (mixedMat U V k A x)ᴴ := by
  ext i j : 1
  rw [mixedMat_entry U V (contDiffAt_adjoint h), conjTranspose_apply, Complex.star_def,
    mixedMat_entry U V h]
  exact (conj_dz_dbar _ _ _ _ (contDiffAt_entries.mp h j i)
    (contDiffAt_entries.mp (contDiffAt_adjoint h) i j) EventuallyEq.rfl).symm

variable [DecidableEq ι]

/-- Only the selected direction must satisfy the holomorphicity condition
on A. The vanishing first derivatives of H are used at the centre alone. -/
theorem mixedMat_congruence (hA : ContDiffAt ℝ 2 A x) (hP : ContDiffAt ℝ 2 P x)
    (ha : IsUnit (A x).det) (hol : barMat U V k A =ᶠ[𝓝 x] fun _ => 0)
    (he : H =ᶠ[𝓝 x] fun y => A y * P y * (A y)ᴴ)
    (hz : zMat U V k H x = 0) (hb : barMat U V k H x = 0) :
    mixedMat U V k H x = A x * mixedMat U V k P x * (A x)ᴴ -
      zMat U V k A x * P x * (zMat U V k A x)ᴴ := by
  have unit := (isUnit_iff_isUnit_det _).mpr ha
  have hQ : ContDiffAt ℝ 2 (fun y => A y * P y) x := hA.mul hP
  have hC := contDiffAt_adjoint hA
  have da := hA.differentiableAt (by norm_num)
  have dp := hP.differentiableAt (by norm_num)
  have dc := hC.differentiableAt (by norm_num)
  have ha₁ : ContDiffAt ℝ 1 A x := hA.of_le (by norm_num)
  have h₀ := hol.eq_of_nhds
  have h₁ : zMat U V k (fun y => (A y)ᴴ) x = 0 := by
    rw [zMat_adjoint U V k ha₁, h₀, conjTranspose_zero]
  have h₂ : mixedMat U V k A x = 0 := by
    rw [mixedMat, zMat, direction_congr _ _ _ hol]
    simp [direction]
  have hzQ : zMat U V k (fun y => A y * P y) x = 0 := by
    apply ((isUnit_conjTranspose _).mpr unit).mul_right_cancel
    rw [zero_mul]
    unfold zMat at hz h₁
    rw [direction_congr _ _ _ he, direction_mul _ _ _ (da.fun_mul dp) dc, h₁, mul_zero,
      add_zero] at hz
    exact hz
  have hbP : barMat U V k P x * (A x)ᴴ = -(P x * (zMat U V k A x)ᴴ) := by
    apply eq_neg_of_add_eq_zero_left
    apply unit.mul_left_cancel
    rw [mul_zero, mul_add, ← mul_assoc, ← mul_assoc]
    have hc := barMat_adjoint U V k ha₁
    unfold barMat at hb h₀ hc
    rw [direction_congr _ _ _ he, direction_mul _ _ _ (da.fun_mul dp) dc,
      direction_mul _ _ _ da dp, h₀, zero_mul, zero_add, hc] at hb
    exact hb
  rw [mixedMat_congr U V k he, mixedMat_mul U V hQ hC k, mixedMat_mul U V hA hP k,
    mixedMat_adjoint U V k hA]
  simp only [h₁, hzQ, h₂, h₀, conjTranspose_zero, mul_zero, zero_mul, zero_add, add_zero]
  rw [add_mul, mul_assoc (zMat U V k A x), hbP, mul_neg, ← mul_assoc, add_comm, sub_eq_add_neg]

end ComplexHessian

namespace ComplexCoordinates
variable [DecidableEq ι] {f : (ι → ℂ) → ι → ℂ} {z : ι → ℂ}
  {G H : (ι → ℂ) → Matrix ι ι ℂ}

theorem jac_smooth_two (hf : ContDiffAt ℂ 3 f z) : ContDiffAt ℝ 2 (jac f) z :=
  contDiffAt_entries.mpr fun i j =>
    contDiffAt_pi.mp (((hf.restrict_scalars ℝ).fderiv_right (m := 2)
      (by norm_num)).clm_apply (contDiffAt_const (c := X i))) j

/-- The mixed derivative in a normal pullback of an arbitrary C² matrix. -/
theorem mixed_congruence (hf : ContDiffAt ℂ 3 f z) (hg : ContDiffAt ℝ 2 G (f z))
    (ha : IsUnit (jac f z).det)
    (he : H =ᶠ[𝓝 z] fun y => jac f y * G (f y) * (jac f y)ᴴ)
    (k : ι) (hz : zMat X Y k H z = 0) (hb : barMat X Y k H z = 0) :
    let A := jac f z
    let Z := zMat X Y k (jac f) z
    mixedMat X Y k H z = A * mixedMat X Y k (G ∘ f) z * Aᴴ - Z * G (f z) * Zᴴ := by
  refine mixedMat_congruence X Y k (jac_smooth_two hf)
    (hg.comp z ((hf.restrict_scalars ℝ).of_le (by norm_num))) ha ?_ he hz hb
  filter_upwards [hf.eventually (by simp)] with y hy
  have hy₂ : ContDiffAt ℂ 2 f y := hy.of_le (by norm_num)
  apply conjTranspose_eq_zero.mp
  rw [← zMat_adjoint X Y k (jac_smooth hy₂)]
  exact zMat_adjoint_jac hy₂ k

end ComplexCoordinates
end Kahler
