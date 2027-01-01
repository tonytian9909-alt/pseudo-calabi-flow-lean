module

public import Kahler.ChartMollify
import Kahler.ComplexHessianMap
import Kahler.LinearizedTrace
import Kahler.HolderSpaces.JetInterpolation
import Kahler.Mollify
import Mathlib.Tactic.Positivity

/-! # Local approximation with the real two-jet and the Laplacian

Pure derivatives are needed for the real Hessian. The estimate on a
compact neighbourhood of the support fixes the inverse metric bound
before the mollifier radius is chosen.
-/
@[expose] public section
namespace Kahler
open Filter Metric Set ComplexHessian ComplexCoordinates MatrixCalculus
open scoped Topology Matrix.Norms.Operator ComplexOrder ContDiff

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}

/-- Uniform control of the value and the real Hessian on a vector space
also controls the first derivative, by the unit-radius Landau inequality. -/
theorem first_dist_of_second {δ : ℝ} (hd : 0 ≤ δ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (near : ∀ y, dist (g y) (f y) ≤ δ ∧
      dist (fderiv ℝ (fderiv ℝ g) y) (fderiv ℝ (fderiv ℝ f) y) ≤ δ) (x : E) :
    dist (fderiv ℝ g x) (fderiv ℝ f x) ≤ 6 * δ := by
  have d : fderiv ℝ (g - f) = fderiv ℝ g - fderiv ℝ f := funext fun y =>
    fderiv_sub (hg.differentiable (by norm_num) y) (hf.differentiable (by norm_num) y)
  have dd (y : E) : ‖fderiv ℝ (fderiv ℝ (g - f)) y‖ ≤ δ := by
    rw [d,fderiv_sub ((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y)
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y)]
    exact (dist_eq_norm (fderiv ℝ (fderiv ℝ g) y) (fderiv ℝ (fderiv ℝ f) y)).symm.trans_le (near y).2
  have h := ball_landau (f := g - f) (z := x) one_pos le_rfl (hg.sub hf).contDiffOn hd le_rfl
    (fun y _ => (dist_eq_norm _ _).symm.trans_le (near y).1)
    (fun y _ => dd y) x (mem_ball_self one_pos)
  rw [d, Pi.sub_apply, div_one] at h
  exact (dist_eq_norm (fderiv ℝ g x) (fderiv ℝ f x)).trans_le
    (h.trans (Real.sqrt_le_iff.mpr ⟨by positivity,le_of_eq (by ring)⟩))

end

namespace ComplexCover.Potential
variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b : a.Potential) (i : κ)
local notation "W" => (ι → ℂ)

theorem localLap_dist {f g : W → ℝ} {y : W} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) :
    |b.localLap i g y - b.localLap i f y| ≤
      Fintype.card ι * (‖(b.metric i y)⁻¹‖ * (Fintype.card ι *
        dist (fderiv ℝ (fderiv ℝ g) y) (fderiv ℝ (fderiv ℝ f) y))) := by
  rw [localLap,localLap,gram_eq_fromRealSecond hf,gram_eq_fromRealSecond hg,
    ← Complex.sub_re,← Matrix.trace_sub,← Matrix.mul_sub,← map_sub]
  rw [dist_eq_norm (fderiv ℝ (fderiv ℝ g) y) (fderiv ℝ (fderiv ℝ f) y)]
  exact (abs_real_trace _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (fromRealSecond_bound _) (norm_nonneg _))) (Nat.cast_nonneg _))

theorem approximate_jet {f : W → ℝ} (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f)
    (hi : tsupport f ⊆ (a.e i).source) {ε : ℝ} (he : 0 < ε) :
    ∃ g : W → ℝ, ContDiff ℝ 4 g ∧ HasCompactSupport g ∧ tsupport g ⊆ (a.e i).source ∧
      ∀ y, |g y - f y| ≤ ε ∧ |b.localLap i g y - b.localLap i f y| ≤ ε ∧
        dist (fderiv ℝ g y) (fderiv ℝ f y) ≤ ε ∧
        dist (fderiv ℝ (fderiv ℝ g) y) (fderiv ℝ (fderiv ℝ f) y) ≤ ε := by
  obtain ⟨ρ,hρ,sub⟩ := hs.isCompact.exists_cthickening_subset_open (a.e i).open_source hi
  have contain := self_subset_thickening hρ (tsupport f)
  have closed := thickening_subset_cthickening ρ (tsupport f)
  let K := cthickening ρ (tsupport f)
  have inv : ContinuousOn (fun z => (b.metric i z)⁻¹) K := fun y hy =>
    (contDiff_inv (contDiff_gram X Y (b.smooth_at (sub hy)) (m := 1) (by norm_num))
      (isUnit_iff_ne_zero.mpr (b.metric_det_pos (sub hy)).ne')).continuousAt.continuousWithinAt
  let cost (y : W) := (Fintype.card ι : ℝ) * (‖(b.metric i y)⁻¹‖ * Fintype.card ι)
  have cc : ContinuousOn cost K := continuousOn_const.mul (inv.norm.mul continuousOn_const)
  obtain ⟨A,cap⟩ := hs.isCompact.cthickening.bddAbove_image cc
  have h6 : 6 ≤ max 6 A := le_max_left _ _
  have hp : 0 < max 6 A := lt_of_lt_of_le (by norm_num) h6
  let δ := ε / max 6 A
  have hd : 0 < δ := div_pos he hp
  have bound {r : ℝ} (h : r ≤ max 6 A) : r * δ ≤ ε :=
    (mul_le_mul_of_nonneg_right h hd.le).trans_eq (mul_div_cancel₀ _ hp.ne')
  have le : δ ≤ ε := by simpa using bound ((show (1:ℝ) ≤ 6 by norm_num).trans h6)
  obtain ⟨g,hg,hk,supp,near⟩ := approximate_hessian hf hs isOpen_thickening contain hd
  have cg : ContDiff ℝ 2 g := hg.of_le (by simp)
  refine ⟨g,hg.of_le (by simp),hk,supp.trans (closed.trans sub),fun y =>
    ⟨(Real.dist_eq _ _).symm.trans_le ((near y).1.trans le),?_,
      (first_dist_of_second hd.le hf cg near y).trans (bound h6),(near y).2.trans le⟩⟩
  by_cases hy : y ∈ K
  · apply (b.localLap_dist i hf.contDiffAt cg.contDiffAt).trans
    rw [← mul_assoc ‖_‖,← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (near y).2 (by positivity)).trans
      (bound ((cap (mem_image_of_mem _ hy)).trans (le_max_right _ _)))
  have eg := notMem_tsupport_iff_eventuallyEq.mp (show y ∉ tsupport g from fun h => hy (closed (supp h)))
  have ef := notMem_tsupport_iff_eventuallyEq.mp (show y ∉ tsupport f from fun h => hy (closed (contain h)))
  rw [localLap,localLap,gram_eq_fromRealSecond hf.contDiffAt,gram_eq_fromRealSecond cg.contDiffAt,
    (eg.trans ef.symm).fderiv.fderiv_eq,sub_self,abs_zero]
  exact he.le

end ComplexCover.Potential
end Kahler
