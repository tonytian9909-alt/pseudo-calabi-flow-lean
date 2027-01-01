module
public import Kahler.ScalarVariation
public import Kahler.MetricSmoothField
import Mathlib.Tactic.NormNum

/-! First variations of a complex Hessian along the local displacement `z ↦ z + t Z(z)`. -/
@[expose] public section
noncomputable section
namespace Kahler
open Set Filter ComplexHessian ComplexCoordinates MatrixCalculus
open scoped Topology Matrix.Norms.Operator ComplexOrder ContDiff

theorem ComplexHessian.joint_gram_order {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℝ → E → ℂ} {t : ℝ} {x : E}
    (X Y : ι → E) {m : ℕ}
    (h : ContDiffAt ℝ (m + 1 + 1) (Function.uncurry u) (t,x)) :
    ContDiffAt ℝ m (Function.uncurry fun r => gram X Y (u r)) (t,x) := by
  obtain ⟨I,hI,U,hU,hp⟩ := mem_nhds_prod_iff.mp (h.eventually (by simp))
  have reg : ContDiffOn ℝ (m + 1 + 1) (Function.uncurry u) (I ×ˢ interior U) :=
    fun q hq => (show ContDiffAt ℝ (m+1+1) (Function.uncurry u) q from
      hp ⟨hq.1,interior_subset hq.2⟩).contDiffWithinAt
  refine contDiffAt_entries.mpr fun i j => ?_
  have z := joint_dbar_on (X j) (Y j) isOpen_interior reg
  exact (joint_dz (X i) (Y i) isOpen_interior z).contDiffAt
    (prod_mem_nhds hI (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hU)))

namespace ComplexCoordinates
variable {ι : Type*}
local notation "E" => (ι → ℂ)

def fieldStep (Z : E → E) (t : ℝ) (y : E) := y + t • Z y

@[simp] theorem fieldStep_zero (Z : E → E) : fieldStep Z 0 = id := by
  funext y
  simp [fieldStep]

variable [Fintype ι]

theorem fieldStep_deriv (Z : E → E) (y : E) :
    HasDerivAt (fun t => fieldStep Z t y) (Z y) 0 := by
  simpa only [one_smul,fieldStep] using ((hasDerivAt_id' (0 : ℝ)).smul_const (Z y)).const_add y

variable {Z : (ι → ℂ) → (ι → ℂ)} {z : ι → ℂ} {v : (ι → ℂ) → ℂ}

theorem fieldStep_smooth (hZ : ContDiffAt ℂ 5 Z z) (t : ℝ) :
    ContDiffAt ℂ 5 (fieldStep Z t) z := by
  change ContDiffAt ℂ 5 (fun y => y + (t : ℂ) • Z y) z
  exact contDiffAt_id.add ((contDiffAt_const (c := (t : ℂ))).smul hZ)

theorem fieldStep_joint (hZ : ContDiffAt ℂ 5 Z z) (hv : ContDiffAt ℝ 5 v z) :
    ContDiffAt ℝ 5 (Function.uncurry fun s => v ∘ fieldStep Z s) (0,z) := by
  have c : ContDiffAt ℝ 5 (Function.uncurry (fieldStep Z)) (0,z) :=
    contDiffAt_snd.add (contDiffAt_fst.smul ((hZ.restrict_scalars ℝ).comp _ contDiffAt_snd))
  refine ContDiffAt.comp (0,z) (g := v) ?_ c
  simpa only [Function.uncurry_apply_pair,fieldStep_zero,id_eq] using hv

theorem gram_fieldStep_deriv [DecidableEq ι] (hZ : ContDiffAt ℂ 5 Z z) (hv : ContDiffAt ℝ 5 v z) :
    HasDerivAt (fun t => gram X Y (v ∘ fieldStep Z t) z)
      (gram X Y (fun y => fderiv ℝ v y (Z y)) z) 0 := by
  refine hasDerivAt_gram X Y (u := fun t => v ∘ fieldStep Z t)
    ((fieldStep_joint hZ hv).of_le (by norm_num)) ?_
  filter_upwards [hv.eventually (by simp)] with y hy
  have h : DifferentiableAt ℝ v (fieldStep Z 0 y) := by
    rw [fieldStep_zero]
    exact hy.differentiableAt (by norm_num)
  have d := h.hasFDerivAt.comp_hasDerivAt 0 (fieldStep_deriv Z y)
  rw [fieldStep_zero] at d
  exact d

theorem fieldStep_direction {W : E → ℝ}
    (hW : ContDiffAt ℝ 1 W z) :
    HasDerivAt (fun t => W (fieldStep Z t z)) (fderiv ℝ W z (Z z)) 0 := by
  have d : DifferentiableAt ℝ W (fieldStep Z 0 z) := by
    rw [fieldStep_zero]
    exact hW.differentiableAt one_ne_zero
  have p := d.hasFDerivAt.comp_hasDerivAt 0 (fieldStep_deriv Z z)
  rw [fieldStep_zero] at p
  exact p

end ComplexCoordinates
end Kahler
