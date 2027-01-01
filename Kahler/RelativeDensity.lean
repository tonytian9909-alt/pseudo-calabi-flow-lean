module

public import Kahler.LinearizedPotential
public import Kahler.CoverResolvent

/-! # Relative log density for a twice differentiable perturbation

The perturbed metric is continuous, even when the perturbing function
lacks the four derivatives required of a cover potential. The same chart
Jacobian acts on both determinants.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open ComplexCoordinates ComplexHessian MatrixCalculus Matrix
open scoped ComplexOrder Matrix.Norms.Operator

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b : a.Potential) {f : M → ℝ} {i j : κ} {y : ι → ℂ}

/-- Logarithm of the perturbed volume relative to the background volume. -/
def relativeDensity (f : M → ℝ) (x : M) : ℝ :=
  (Complex.log (b.metric (a.index x) (a.point x) + a.hessian f (a.index x) (a.point x)).det).re -
    (Complex.log (b.metric (a.index x) (a.point x)).det).re

theorem metric_add_hessian_transition (hf : a.Twice f) (hi : y ∈ (a.e i).source)
    (hj : a.e i y ∈ (a.e j).target) :
    b.metric i y + a.hessian f i y =
      jac (a.tr i j) y * (b.metric j (a.tr i j y) + a.hessian f j (a.tr i j y)) *
        (jac (a.tr i j) y)ᴴ := by
  rw [Matrix.mul_add, Matrix.add_mul, b.congruence hi hj]
  exact congrArg (_ + ·) (hessian_transition hf hi hj)

section
variable (hf : a.Twice f)
  (pos : ∀ i y, y ∈ (a.e i).source → (b.metric i y + a.hessian f i y).PosDef)
include hf pos

theorem relativeDensity_transition (hi : y ∈ (a.e i).source) (hj : a.e i y ∈ (a.e j).target) :
    (Complex.log (b.metric i y + a.hessian f i y).det).re - (Complex.log (b.metric i y).det).re =
      (Complex.log (b.metric j (a.tr i j y) + a.hessian f j (a.tr i j y)).det).re -
        (Complex.log (b.metric j (a.tr i j y)).det).re :=
  congrArg Complex.re (logDet_sub_congruence (b.metric_add_hessian_transition hf hi hj)
    (b.congruence hi hj) (pos i y hi).det_pos.ne' (b.metric_det_pos hi).ne')

theorem relativeDensity_eq (hi : y ∈ (a.e i).source) :
    b.relativeDensity f (a.e i y) =
      (Complex.log (b.metric i y + a.hessian f i y).det).re - (Complex.log (b.metric i y).det).re :=
  (b.relativeDensity_transition hf pos hi (a.mem (a.e i y))).symm

theorem continuous_relativeDensity : Continuous (b.relativeDensity f) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨i,hi⟩ := a.covers x
  apply ((a.e i).continuousAt_iff_continuousAt_comp_right hi).mpr
  have hy := (a.e i).map_target hi
  have hn := (a.e i).open_source.mem_nhds hy
  have cb := contDiff_gram X Y (b.smooth_at hy) (m := 0) (by norm_num)
  have cf := contDiff_gram X Y ((PotentialChart.smooth_complexify (hf i)).contDiffAt hn)
    (m := 0) (by norm_num)
  have cg := contDiff_logDet (cb.add cf)
    (Complex.mem_slitPlane_iff.mpr (.inl (Complex.pos_iff.mp (pos i _ hy).det_pos).1))
  refine (cg.continuousAt.re.sub (b.smooth_logDet hy).continuousAt.re).congr ?_
  filter_upwards [hn] with z hz
  exact (b.relativeDensity_eq hf pos hz).symm

end

/-- For a represented potential this agrees with the smooth log ratio. -/
theorem Represents.relativeDensity_eq_ratio {b u : a.Potential} (h : b.Represents u f) :
    b.relativeDensity f = b.ratio u := by
  funext x
  rw [relativeDensity, hessian, h.gram (a.point_mem x), add_sub_cancel]
  rfl

end Kahler.ComplexCover.Potential
