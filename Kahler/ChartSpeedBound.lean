module

public import Kahler.SpeedDual
import Mathlib.Analysis.Calculus.MeanValue

/-! # Gradient bounds on straight chart segments

The norm of the real differential is √2 times the length of ∂f.
Use the chart carrying the segment, even when the default chart changes
along the path. No global metric comparison is needed.
-/

@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} (k : a.Potential)

theorem step_bound {f : X → ℝ} {L : ℝ} (hf : a.Twice f) (hl : 0 ≤ L)
    (bound : ∀ x, Real.sqrt 2 * k.length f x ≤ L) {x y : X} {r : ℝ}
    (hr : 0 ≤ r) (e : k.step x y r) : |f x - f y| ≤ L * r := by
  obtain ⟨i,z,v,rfl,rfl,seg⟩ := e
  let γ (t : ℝ) := z + t • v
  let F := f ∘ a.e i
  have path (t : ℝ) : HasDerivAt γ v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add z
  have df (t : ℝ) (ht : t ∈ Icc 0 1) : DifferentiableAt ℝ F (γ t) :=
    ((hf i).contDiffAt ((a.e i).open_source.mem_nhds (seg t ht).1)).differentiableAt (by decide)
  have der (t : ℝ) (ht : t ∈ Icc 0 1) :
      HasDerivWithinAt (F ∘ γ) (fderiv ℝ F (γ t) v) (Icc 0 1) t :=
    ((df t ht).hasFDerivAt.comp_hasDerivAt t (path t)).hasDerivWithinAt
  have control (t : ℝ) (ht : t ∈ Ico 0 1) : ‖fderiv ℝ F (γ t) v‖ ≤ L * r := by
    obtain ⟨src,cost⟩ := seg t (mem_Icc_of_Ico ht)
    rw [← k.speed_sq src] at cost
    have le := (sq_le_sq₀ (k.speed_nonneg _ _ _) hr).mp cost
    have h := bound (a.e i (γ t))
    rw [k.length_chart f src, ← k.localGradientSq_eq_chartNormSq] at h
    rw [Real.norm_eq_abs]
    exact ((k.speed_bound_iff_at src (df t (mem_Icc_of_Ico ht)) hl).mpr h v).trans
      (mul_le_mul_of_nonneg_left le hl)
  rw [abs_sub_comm]
  simpa only [F, γ, Function.comp_apply, one_smul, zero_smul, add_zero, Real.norm_eq_abs] using
    norm_image_sub_le_of_norm_deriv_le_segment_01' der control

end Kahler.ComplexCover.Potential
