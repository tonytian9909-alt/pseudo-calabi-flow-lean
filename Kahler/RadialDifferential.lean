module

public import Kahler.CoordinateJacobian
public import Kahler.ScalarHessian
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-! # Wirtinger derivatives of the radial contraction

The segment parameter is real. Its derivative therefore sees both
complex components of the differential, while only ∂ differentiates
the holomorphic factor in the radial contraction.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCoordinates
open ComplexHessian Set
open scoped ComplexConjugate ContDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "W" => (ι → ℂ)

/-- Reconstruct the real directional derivative from ∂ and ∂̄. -/
theorem fderiv_wirtinger (f : W → ℂ) (z v : W) :
    fderiv ℝ f z v = ∑ k, (v k * dz (X k) (Y k) f z + conj (v k) * dbar (X k) (Y k) f z) := by
  conv_lhs => rw [expand v, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have split : v k • X k = (v k).re • X k + (v k).im • Y k := by
    rw [Y_eq,← Complex.coe_smul,← Complex.coe_smul,smul_smul,← add_smul,Complex.re_add_im]
  rw [split,map_add,map_smul,map_smul,Complex.real_smul,Complex.real_smul]
  apply Complex.ext <;> simp [dz,dbar,Complex.mul_re,Complex.mul_im] <;> ring

namespace Radial
variable {a z : ι → ℂ} {U : Set (ι → ℂ)} {t : ℝ} {F : ι → (ι → ℂ) → ℂ}

def ray (a z : W) (t : ℝ) := a + t • (z-a)

omit [DecidableEq ι] [Fintype ι] in
theorem ray_mem (cv : Convex ℝ U) (ha : a ∈ U) (hz : z ∈ U) (ht : t ∈ Icc 0 1) :
    ray a z t ∈ U := by
  have h := cv ha hz (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  rw [ray,smul_sub,← add_sub_assoc,add_sub_right_comm]
  simpa only [sub_smul,one_smul] using h

def kernel (a : W) (F : ι → W → ℂ) (z : W) (t : ℝ) :=
  (t : ℂ) * ∑ k, (z k - a k) * F k (ray a z t)

omit [DecidableEq ι] in
theorem kernel_smooth (cv : Convex ℝ U) (ha : a ∈ U)
    (reg : ∀ k, ContDiffOn ℝ ∞ (F k) U) :
    ContDiffOn ℝ ∞ (Function.uncurry (kernel a F)) (U ×ˢ Icc (0 : ℝ) 1) := by
  have d : ContDiff ℝ ∞ (fun p : W × ℝ => ray a p.1 p.2) :=
    contDiff_const.add (contDiff_snd.smul (contDiff_fst.sub contDiff_const))
  refine (Complex.ofRealCLM.contDiff.comp contDiff_snd).contDiffOn.mul ?_
  refine ContDiffOn.sum fun k _ => ?_
  exact (((contDiff_apply ℝ (fun _ : ι => ℂ) k).comp contDiff_fst).sub contDiff_const).contDiffOn.mul
    ((reg k).comp d.contDiffOn fun _ hp => ray_mem cv ha hp.1 hp.2)

private theorem dir_projection (s : ℂ) (i k : ι) (a z : W) :
    dir (X i) (Y i) s (fun w => w k - a k) z =
      if k = i then (2:ℂ)⁻¹ * (1 + s * Complex.I) else 0 := by
  let p : W →L[ℝ] ℂ := ContinuousLinearMap.proj k
  have h : HasFDerivAt (fun w => w k - a k) p z := p.hasFDerivAt.sub_const _
  rw [dir,h.fderiv]
  by_cases e : k = i <;> simp [p,X,Y,e]

private theorem dir_ray (s : ℂ) (i : ι) {f : W → ℂ}
    (df : DifferentiableAt ℝ f (ray a z t)) :
    dir (X i) (Y i) s (fun w => f (ray a w t)) z =
      (t : ℂ) * dir (X i) (Y i) s f (ray a z t) := by
  have line : HasFDerivAt (fun w => ray a w t) (t • ContinuousLinearMap.id ℝ W) z :=
    (((hasFDerivAt_id (𝕜 := ℝ) z).sub_const a).const_smul t).const_add a
  have e := (df.hasFDerivAt.comp z line).fderiv
  simp only [Function.comp_def] at e
  simp only [dir,e,ContinuousLinearMap.comp_apply,_root_.smul_apply,
    ContinuousLinearMap.id_apply,map_smul,Complex.real_smul]
  ring

private theorem dir_kernel (s : ℂ) (i : ι) (d : ∀ k, DifferentiableAt ℝ (F k) (ray a z t)) :
    dir (X i) (Y i) s (fun w => kernel a F w t) z =
      (t : ℂ) * (F i (ray a z t) * ((2:ℂ)⁻¹ * (1 + s * Complex.I)) +
        t * ∑ k, (z k - a k) * dir (X i) (Y i) s (F k) (ray a z t)) := by
  let G (k : ι) (w : W) := (w k - a k) * F k (ray a w t)
  have line : DifferentiableAt ℝ (fun w => ray a w t) z :=
    ((differentiableAt_id.sub_const a).const_smul t).const_add a
  have dp (k : ι) : DifferentiableAt ℝ (fun w : W => w k - a k) z :=
    ((ContinuousLinearMap.proj k : W →L[ℝ] ℂ).differentiableAt).sub_const _
  have dg (k : ι) : DifferentiableAt ℝ (G k) z := (dp k).fun_mul ((d k).comp z line)
  have inner : dir (X i) (Y i) s (fun w => ∑ k, G k w) z =
      ∑ k, dir (X i) (Y i) s (G k) z := by
    simp only [dir,fderiv_fun_sum (fun k _ => dg k),_root_.sum_apply,
      Finset.mul_sum,← Finset.sum_add_distrib]
  have term (k : ι) : dir (X i) (Y i) s (G k) z =
      (if k = i then F k (ray a z t) * ((2:ℂ)⁻¹ * (1 + s * Complex.I)) else 0) +
        (t : ℂ) * ((z k - a k) * dir (X i) (Y i) s (F k) (ray a z t)) := by
    have comp : DifferentiableAt ℝ (fun w => F k (ray a w t)) z := (d k).comp z line
    unfold G
    rw [ScalarHessian.dir_mul _ _ _ (dp k) comp,dir_ray _ _ (d k),dir_projection]
    rw [mul_ite,mul_zero]
    ring
  have sum : DifferentiableAt ℝ (fun w => ∑ k, G k w) z :=
    DifferentiableAt.fun_sum fun k _ => dg k
  change dir _ _ _ (fun w => (t : ℂ) * ∑ k, G k w) z = _
  rw [ScalarHessian.dir_mul _ _ _ (differentiableAt_const (c := (t : ℂ))) sum,inner]
  simp only [term,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.mul_sum]
  simp [dir]

theorem dz_kernel (i : ι) (d : ∀ k, DifferentiableAt ℝ (F k) (ray a z t)) :
    dz (X i) (Y i) (fun w => kernel a F w t) z =
      (t : ℂ) * (F i (ray a z t) +
        t * ∑ k, (z k - a k) * dz (X i) (Y i) (F k) (ray a z t)) := by
  rw [dz_eq,dir_kernel _ _ d]
  norm_num [Complex.I_mul_I]

theorem dbar_kernel (i : ι) (d : ∀ k, DifferentiableAt ℝ (F k) (ray a z t)) :
    dbar (X i) (Y i) (fun w => kernel a F w t) z =
      (t : ℂ) * (t * ∑ k, (z k - a k) * dbar (X i) (Y i) (F k) (ray a z t)) := by
  rw [dbar_eq,dir_kernel _ _ d]
  simp [Complex.I_mul_I]

end Radial
end Kahler.ComplexCoordinates
