module

public import Kahler.ComplexCover
public import Kahler.CoordinateInverse
import Mathlib.Tactic.NormNum

/-! # The log-volume ratio on a complex cover

The same transition Jacobian acts on both metrics. Its determinant
cancels before taking the real part, so the principal logarithms give
compatible complex representatives. Positivity makes them real.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open ComplexCoordinates ComplexHessian MatrixCalculus Filter
open PotentialChart (complexify)
open scoped ComplexOrder Matrix.Norms.Operator Topology

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b u : a.Potential) {i j : κ} {y : ι → ℂ}

/-- The real scalar F with reference potential b and moving potential u. -/
def ratio (x : M) : ℝ :=
  (logDet (u.metric (a.index x)) (a.point x) -
    logDet (b.metric (a.index x)) (a.point x)).re

theorem metric_det_pos (hi : y ∈ (a.e i).source) : 0 < (b.metric i y).det :=
  (b.positive i y hi).det_pos

theorem logDet_real (hi : y ∈ (a.e i).source) :
    logDet (b.metric i) y = (Real.log (b.metric i y).det.re : ℂ) := by
  have hp := Complex.pos_iff.mp (b.metric_det_pos hi)
  rw [logDet, Complex.ofReal_log hp.1.le]
  exact congrArg Complex.log (Complex.ext rfl hp.2.symm)

theorem smooth_logDet_of {m k : WithTop ℕ∞} (hk : m + 2 ≤ k)
    (hi : y ∈ (a.e i).source) (h : ContDiffOn ℝ k (b.v i) (a.e i).source) :
    ContDiffAt ℝ m (logDet (b.metric i)) y :=
  contDiff_logDet (contDiff_gram X Y ((PotentialChart.smooth_complexify h).contDiffAt
    ((a.e i).open_source.mem_nhds hi)) hk)
    (Complex.mem_slitPlane_iff.mpr (.inl (Complex.pos_iff.mp (b.metric_det_pos hi)).1))

theorem smooth_logDet (hi : y ∈ (a.e i).source) :
    ContDiffAt ℝ 2 (logDet (b.metric i)) y :=
  b.smooth_logDet_of (by norm_num) hi (b.smooth i)

theorem logDet_sub_transition (hi : y ∈ (a.e i).source) (hj : a.e i y ∈ (a.e j).target) :
    logDet (u.metric i) y - logDet (b.metric i) y =
      logDet (u.metric j) (a.tr i j y) - logDet (b.metric j) (a.tr i j y) :=
  logDet_sub_congruence (u.congruence hi hj) (b.congruence hi hj)
    (u.metric_det_pos hi).ne' (b.metric_det_pos hi).ne'

/-- Any chart containing the point computes the same scalar. -/
theorem ratio_eq (hi : y ∈ (a.e i).source) :
    b.ratio u (a.e i y) = (logDet (u.metric i) y - logDet (b.metric i) y).re :=
  congrArg Complex.re (b.logDet_sub_transition u hi (a.mem (a.e i y))).symm

theorem ratio_log (hi : y ∈ (a.e i).source) :
    b.ratio u (a.e i y) = Real.log (u.metric i y).det.re - Real.log (b.metric i y).det.re := by
  rw [b.ratio_eq u hi, u.logDet_real hi, b.logDet_real hi, ← Complex.ofReal_sub,
    Complex.ofReal_re]

theorem ofReal_ratio (hi : y ∈ (a.e i).source) :
    (b.ratio u (a.e i y) : ℂ) = logDet (u.metric i) y - logDet (b.metric i) y := by
  rw [b.ratio_log u hi, Complex.ofReal_sub, u.logDet_real hi, b.logDet_real hi]

/-- Germ form for Wirtinger differentiation inside a fixed chart. -/
theorem ratio_germ (hi : y ∈ (a.e i).source) :
    complexify (b.ratio u ∘ a.e i) =ᶠ[𝓝 y] logDet (u.metric i) - logDet (b.metric i) := by
  filter_upwards [(a.e i).open_source.mem_nhds hi] with z hz
  exact b.ofReal_ratio u hz

/-- Two spatial derivatives are spent on the metric. In particular the
third derivatives in a gradient Bochner test follow from C⁵ potentials. -/
theorem smooth_ratio_of {m k : WithTop ℕ∞} (hk : m + 2 ≤ k)
    (hb : ContDiffOn ℝ k (b.v i) (a.e i).source)
    (hu : ContDiffOn ℝ k (u.v i) (a.e i).source) :
    ContDiffOn ℝ m (b.ratio u ∘ a.e i) (a.e i).source := by
  have h : ContDiffOn ℝ m (logDet (u.metric i) - logDet (b.metric i)) (a.e i).source :=
    fun _ hy => ((u.smooth_logDet_of hk hy hu).sub
      (b.smooth_logDet_of hk hy hb)).contDiffWithinAt
  exact (Complex.reCLM.contDiff.comp_contDiffOn h).congr (fun _ hy => b.ratio_eq u hy)

theorem smooth_ratio (i : κ) :
    ContDiffOn ℝ 2 (b.ratio u ∘ a.e i) (a.e i).source :=
  b.smooth_ratio_of u (by norm_num) (b.smooth i) (u.smooth i)

theorem continuous_ratio : Continuous (b.ratio u) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨i, hi⟩ := a.covers x
  apply ((a.e i).continuousAt_iff_continuousAt_comp_right hi).mpr
  exact (b.smooth_ratio u i).continuousOn.continuousAt
    ((a.e i).open_source.mem_nhds ((a.e i).map_target hi))

theorem exp_ratio (hi : y ∈ (a.e i).source) :
    Real.exp (b.ratio u (a.e i y)) = (u.metric i y).det.re / (b.metric i y).det.re := by
  rw [b.ratio_log u hi, Real.exp_sub, Real.exp_log (Complex.pos_iff.mp (u.metric_det_pos hi)).1,
    Real.exp_log (Complex.pos_iff.mp (b.metric_det_pos hi)).1]

theorem exp_ratio_mul (hi : y ∈ (a.e i).source) :
    Real.exp (b.ratio u (a.e i y)) * (b.metric i y).det.re = (u.metric i y).det.re :=
  (eq_div_iff (Complex.pos_iff.mp (b.metric_det_pos hi)).1.ne').mp (b.exp_ratio u hi)

end Kahler.ComplexCover.Potential
