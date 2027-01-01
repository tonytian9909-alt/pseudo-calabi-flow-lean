module

public import Kahler.CoverGradient
import Mathlib.Tactic.NormNum

/-! # The complex Laplacian on a cover

A scalar Hessian transforms by the same congruence as each metric.
The resulting trace is a scalar in every chart. At a normal point the
first metric gives the unweighted sum and the second gives the sum
weighted by the inverse eigenvalues. Away from the point the inverse
of the first metric must still be retained in the complex Laplacian.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open ComplexCoordinates ComplexHessian MatrixCalculus Filter Matrix
open PotentialChart (complexify smooth_complexify)
open scoped Matrix.Norms.Operator ComplexOrder ComplexConjugate Topology

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b u : a.Potential) {i j : κ} {y : ι → ℂ} {f : M → ℝ}

/-- In fixed chart coordinates. The two Wirtinger factors are already in gram. -/
abbrev chartLap (f : M → ℝ) (i : κ) (y : ι → ℂ) : ℂ :=
  ((b.metric i y)⁻¹ * gram X Y (complexify (f ∘ a.e i)) y).trace

def laplacian (f : M → ℝ) (x : M) : ℝ := (b.chartLap f (a.index x) (a.point x)).re

/-- For the Hessian transformation law it suffices to have a C² germ in
the target coordinates of the transition. -/
theorem hessian_transition_at (hi : y ∈ (a.e i).source) (hj : a.e i y ∈ (a.e j).target)
    (hf : ContDiffAt ℝ 2 (f ∘ a.e j) (a.tr i j y)) :
    gram X Y (complexify (f ∘ a.e i)) y =
      jac (a.tr i j) y * gram X Y (complexify (f ∘ a.e j)) (a.tr i j y) * (jac (a.tr i j) y)ᴴ := by
  have ht : ContDiffAt ℂ 2 (a.tr i j) y := (a.transition i j y hi hj).of_le (by norm_num)
  have hc : ContDiffAt ℝ 2 (complexify (f ∘ a.e j)) (a.tr i j y) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _ hf
  apply (hol ht).hessian_of_germ hc
  filter_upwards [a.tr_local hi hj] with z hz
  exact congrArg (complexify f) hz.symm

theorem chartLap_change_at (hi : y ∈ (a.e i).source) (hj : a.e i y ∈ (a.e j).target)
    (hf : ContDiffAt ℝ 2 (f ∘ a.e j) (a.tr i j y)) :
    b.chartLap f i y = b.chartLap f j (a.tr i j y) :=
  relative_trace_change (a.tr_unit hi hj) (b.congruence hi hj) (hessian_transition_at hi hj hf)

/-- Use the transition from the preferred chart to the given one. No
regularity outside the chosen local coordinates is required. -/
theorem laplacian_chart_at (hi : y ∈ (a.e i).source) (hf : ContDiffAt ℝ 2 (f ∘ a.e i) y) :
    b.laplacian f (a.e i y) = (b.chartLap f i y).re := by
  have hj : a.e (a.index (a.e i y)) (a.point (a.e i y)) ∈ (a.e i).target := by
    rw [a.point_eq]
    exact (a.e i).map_source hi
  have ht : a.tr (a.index (a.e i y)) i (a.point (a.e i y)) = y := by
    rw [ComplexCover.tr, Function.comp_apply, a.point_eq, (a.e i).left_inv hi]
  rw [laplacian, b.chartLap_change_at (f := f) (a.point_mem _) hj (ht.symm ▸ hf), ht]

variable (hf : ∀ i, ContDiffOn ℝ 2 (f ∘ a.e i) (a.e i).source)

include hf

theorem hessian_transition (hi : y ∈ (a.e i).source) (hj : a.e i y ∈ (a.e j).target) :
    gram X Y (complexify (f ∘ a.e i)) y =
      jac (a.tr i j) y * gram X Y (complexify (f ∘ a.e j)) (a.tr i j y) * (jac (a.tr i j) y)ᴴ :=
  hessian_transition_at hi hj ((hf j).contDiffAt ((a.e j).open_source.mem_nhds (a.tr_mem hj)))

theorem chartLap_change (hi : y ∈ (a.e i).source) (hj : a.e i y ∈ (a.e j).target) :
    b.chartLap f i y = b.chartLap f j (a.tr i j y) :=
  b.chartLap_change_at hi hj ((hf j).contDiffAt ((a.e j).open_source.mem_nhds (a.tr_mem hj)))

theorem laplacian_chart (hi : y ∈ (a.e i).source) :
    b.laplacian f (a.e i y) = (b.chartLap f i y).re :=
  b.laplacian_chart_at hi ((hf i).contDiffAt ((a.e i).open_source.mem_nhds hi))

theorem chartLap_eq (hi : y ∈ (a.e i).source) :
    b.chartLap f i y = (b.laplacian f (a.e i y) : ℂ) := by
  have hh : (gram X Y (complexify (f ∘ a.e i)) y)ᴴ = gram X Y (complexify (f ∘ a.e i)) y := by
    ext k l : 1
    exact conj_metric X Y ((smooth_complexify (hf i)).contDiffAt
      ((a.e i).open_source.mem_nhds hi)) (fun _ => Complex.conj_ofReal _) l k
  have hg : (b.metric i y)ᴴ = b.metric i y := (b.positive i y hi).isHermitian.eq
  rw [b.laplacian_chart hf hi]
  symm
  apply Complex.conj_eq_iff_re.mp
  rw [chartLap, ← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul,
    conjTranspose_nonsing_inv, hh, hg, trace_mul_comm]

theorem frame_hessian_germ (x : M) :
    ∀ᶠ z in 𝓝 0, let c := b.coordinates u x
      gram X Y (b.pull u f x) z =
      jac c.map z * gram X Y (complexify (f ∘ a.e (a.index x))) (c.map z) * (jac c.map z)ᴴ := by
  let c := b.coordinates u x
  filter_upwards [c.coord.smooth_at.eventually (by simp), b.param_mem u x] with z hz hm
  exact gram_pullback (b := complexify (f ∘ a.e (a.index x))) (hz.of_le (by norm_num))
    ((smooth_complexify (hf (a.index x))).contDiffAt ((a.e _).open_source.mem_nhds hm))

/-- The full variable-coefficient operator in a fixed neighbourhood of the centre. -/
theorem frame_complexLap (x : M) :
    (b.frame u x).complexLap (b.pull u f x) =ᶠ[𝓝 0] b.pull u (b.laplacian f) x := by
  filter_upwards [b.frame_metric_germ u x, b.frame_hessian_germ u hf x, b.param_mem u x]
    with z h hh hm
  obtain ⟨ha, _, hb⟩ := h
  rw [NormalPair.complexLap, NormalPair.traceBase, NormalPair.inverseBase, trace_mul_comm]
  exact (relative_trace_change ha hb hh).trans (b.chartLap_eq hf hm)

theorem frame_complexLap_chart (hi : y ∈ (a.e i).source) :
    (b.frame u (a.e i y)).complexLap (b.pull u f (a.e i y)) 0 = b.chartLap f i y := by
  rw [b.chartLap_eq hf hi]
  simpa only [pull, complexify, Function.comp_apply, param_center] using
    (b.frame_complexLap u hf (a.e i y)).eq_of_nhds

theorem frame_normalLap (x : M) :
    (b.frame u x).normalLap (b.pull u f x) = b.laplacian f x := by
  rw [← (b.frame u x).complexLap_re, show (b.frame u x).x = 0 from rfl,
    (b.frame_complexLap u hf x).eq_of_nhds, pull, complexify, Function.comp_apply, param_center,
    Complex.ofReal_re]

theorem frame_lap (x : M) :
    (b.frame u x).lap (b.pull u f x) = u.laplacian f x := by
  obtain ⟨ha, hg, _⟩ := (b.frame_metric_germ u x).self_of_nhds
  have hh := (b.frame_hessian_germ u hf x).self_of_nhds
  have ht := congrArg Complex.re (relative_trace_change ha hg hh)
  let s := b.frame u x
  have hw : (s.g s.x)⁻¹ = ((1 : ℝ) : ℂ) • weights s.w := by
    rw [s.inv_g, Complex.ofReal_one, one_smul]
  have h := density_trace s.X s.Y (x := s.x) hw (b.pull u f x)
  rw [one_mul] at h
  refine h.symm.trans (ht.trans ?_)
  rw [(b.coordinates u x).center]
  rfl

theorem frame_normalLap_chart (hi : y ∈ (a.e i).source) :
    (b.frame u (a.e i y)).normalLap (b.pull u f (a.e i y)) = (b.chartLap f i y).re :=
  (b.frame_normalLap u hf _).trans (b.laplacian_chart hf hi)

theorem frame_lap_chart (hi : y ∈ (a.e i).source) :
    (b.frame u (a.e i y)).lap (b.pull u f (a.e i y)) = (u.chartLap f i y).re :=
  (b.frame_lap u hf _).trans (u.laplacian_chart hf hi)

theorem frame_lap_swap (x : M) :
    (b.frame u x).lap (b.pull u f x) = (u.frame b x).normalLap (u.pull b f x) :=
  (b.frame_lap u hf x).trans (u.frame_normalLap b hf x).symm

/-- For differentiation in the swapped frame, pull the scalar of the
original frame back to the new chart before comparing the two germs. -/
theorem frame_complexLap_swap (x : M) :
    (u.frame b x).complexLap (u.pull b f x) =ᶠ[𝓝 0]
      u.pull b (fun y => (b.frame u y).lap (b.pull u f y)) x := by
  simp_rw [b.frame_lap u hf]
  exact u.frame_complexLap b hf x

omit hf in
/-- A C⁴ metric potential supports up to two further derivatives of the trace. -/
theorem smooth_laplacian {n : WithTop ℕ∞} (hn : n ≤ 2)
    (h : ∀ j, ContDiffOn ℝ (n + 2) (f ∘ a.e j) (a.e j).source) (i : κ) :
    ContDiffOn ℝ n (b.laplacian f ∘ a.e i) (a.e i).source := by
  have ht : ∀ j, ContDiffOn ℝ 2 (f ∘ a.e j) (a.e j).source :=
    fun j => (h j).of_le le_add_self
  intro y hy
  have hg : ContDiffAt ℝ 2 (b.metric i) y := contDiff_gram X Y (b.smooth_at hy) (by norm_num)
  have hi := contDiff_inv (hg.of_le hn) (isUnit_iff_ne_zero.mpr (b.positive i y hy).det_pos.ne')
  have hh := contDiff_gram X Y ((smooth_complexify (h i)).contDiffAt
    ((a.e i).open_source.mem_nhds hy)) (m := n) le_rfl
  have dt := (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap.contDiff.contDiffAt.comp y
    (hi.mul hh)
  refine ((Complex.reCLM.contDiff.contDiffAt.comp y dt).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(a.e i).open_source.mem_nhds hy] with z hz
  exact b.laplacian_chart ht hz

theorem continuous_laplacian : Continuous (b.laplacian f) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨i, hi⟩ := a.covers x
  apply ((a.e i).continuousAt_iff_continuousAt_comp_right hi).mpr
  have h := b.smooth_laplacian (n := 0) (by norm_num) (by simpa only [zero_add] using hf) i
  exact h.continuousOn.continuousAt ((a.e i).open_source.mem_nhds ((a.e i).map_target hi))

end Kahler.ComplexCover.Potential
