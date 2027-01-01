module

public import Kahler.ComplexCoordinates
public import Kahler.GramLinear
import Mathlib.Tactic.NormNum

/-! # Pluriharmonicity of the log Jacobian term

At a nonzero value of a holomorphic scalar, divide by that value before
taking a logarithm. The quotient is one at the centre, so no restriction
on the argument of the original determinant is needed.
-/
@[expose] public section
namespace Kahler.ComplexCoordinates
open ComplexHessian Filter
open scoped Topology ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {z : ι → ℂ}
  {g : (ι → ℂ) → ℂ} {f : (ι → ℂ) → ι → ℂ}

/-- The antiholomorphic derivative vanishes on a neighbourhood. -/
theorem gram_holomorphic (hg : ContDiffAt ℂ 2 g z) : gram X Y g z = 0 := by
  ext i j : 1
  have e : dbar (X j) (Y j) g =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [hg.eventually (by simp)] with y hy
    rw [dbar, Y_eq, (hy.differentiableAt (by norm_num)).fderiv_restrictScalars ℝ]
    change (fderiv ℂ g y (X j) + Complex.I * fderiv ℂ g y (Complex.I • X j)) / 2 = 0
    simp [map_smul, ← mul_assoc]
  change dz (X i) (Y i) (dbar (X j) (Y j) g) z = 0
  rw [dz_congr _ _ e]
  simp [dz]

theorem gram_add_conj (hg : ContDiffAt ℂ 2 g z) :
    gram X Y (g + fun y => conj (g y)) z = 0 := by
  have h := hg.restrict_scalars ℝ
  have hc : ContDiffAt ℝ 2 (fun y => conj (g y)) z := Complex.conjCLE.contDiff.contDiffAt.comp z h
  rw [gram_add X Y h hc, gram_holomorphic hg, zero_add]
  ext i j : 1
  rw [gram, Matrix.of_apply, metric,
    ← conj_dz_dbar (X j) (Y j) (X i) (Y i) h hc EventuallyEq.rfl]
  change conj (gram X Y g z j i) = 0
  rw [gram_holomorphic hg, Matrix.zero_apply, map_zero]

/-- The logarithm of the squared norm of a nonvanishing holomorphic
scalar is pluriharmonic. Only nonvanishing at the centre is required. -/
theorem gram_log_norm (hg : ContDiffAt ℂ 2 g z) (hn : g z ≠ 0) :
    gram X Y (fun y => (Real.log (‖g y‖ ^ 2) : ℂ)) z = 0 := by
  let L := fun y => Complex.log (g y / g z) + Complex.log (g z)
  have hs : g z / g z ∈ Complex.slitPlane := by rw [div_self hn]; exact Complex.one_mem_slitPlane
  have hL : ContDiffAt ℂ 2 L z :=
    ((Complex.contDiffAt_log hs).comp z (hg.div_const (g z))).add contDiffAt_const
  have he : (fun y => (Real.log (‖g y‖ ^ 2) : ℂ)) =ᶠ[𝓝 z] (L + fun y => conj (L y)) := by
    filter_upwards [hg.continuousAt.eventually_ne hn] with y hy
    have hr : (L y).re = Real.log ‖g y‖ := by
      unfold L
      rw [Complex.add_re, Complex.log_re, Complex.log_re, norm_div,
        Real.log_div (norm_ne_zero_iff.mpr hy) (norm_ne_zero_iff.mpr hn), sub_add_cancel]
    rw [Pi.add_apply, Complex.add_conj, hr, Real.log_pow]
    norm_num
  refine Eq.trans ?_ (gram_add_conj hL)
  exact gram_congr _ _ he

/-- Holomorphic regularity of the determinant in the row convention. -/
theorem jac_det_smooth (hf : ContDiffAt ℂ 3 f z) :
    ContDiffAt ℂ 2 (fun y => (jac f y).det) z := by
  have e (i j : ι) : ContDiffAt ℂ 2 (fun y => jac f y i j) z := by
    apply (contDiffAt_pi.mp ((hf.fderiv_right (m := 2) (by norm_num)).clm_apply
      (contDiffAt_const (c := X i))) j).congr_of_eventuallyEq
    filter_upwards [hf.eventually (by simp)] with y hy
    exact jac_apply (hy.differentiableAt (by norm_num)) i j
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => e (σ i) i)

/-- The Jacobian correction to the log volume has zero mixed Hessian. -/
theorem jac_log_norm (hf : ContDiffAt ℂ 3 f z) (hu : IsUnit (jac f z).det) :
    gram X Y (fun y => (Real.log (‖(jac f y).det‖ ^ 2) : ℂ)) z = 0 :=
  gram_log_norm (jac_det_smooth hf) hu.ne_zero

end Kahler.ComplexCoordinates
