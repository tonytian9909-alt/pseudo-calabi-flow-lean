module

public import Kahler.NormalCover
import Mathlib.Tactic.NormNum

/-! # The trace in pointwise normal coordinates

A common congruence relates the two metrics on a neighbourhood of
each centre. This identifies the whole trace germ with a scalar on the
cover without choosing eigenvectors continuously. Interchanging the
potentials interchanges the forward and inverse traces.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Filter ComplexCoordinates ComplexHessian MatrixCalculus
open PotentialChart (complexify)
open scoped Matrix Matrix.Norms.Operator Topology ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b u : a.Potential) {i : κ} {y : ι → ℂ}

private theorem pair_gram (x : M) :
    (b.frame u x).g = gram X Y (u.localPotential (a.index x) ∘ (b.coordinates u x).map) ∧
    (b.frame u x).g₀ = gram X Y (b.localPotential (a.index x) ∘ (b.coordinates u x).map) :=
  ⟨rfl, rfl⟩

/-- Both metrics use the same actual derivative away from the centre. -/
theorem frame_metric_germ (x : M) :
    ∀ᶠ z in 𝓝 0, let c := b.coordinates u x
      let A := jac c.map z
      IsUnit A.det ∧
      (b.frame u x).g z = A * u.metric (a.index x) (c.map z) * Aᴴ ∧
      (b.frame u x).g₀ z = A * b.metric (a.index x) (c.map z) * Aᴴ := by
  let c := b.coordinates u x
  have h : ContDiffAt ℂ 2 c.map 0 := c.coord.smooth_at.of_le (by norm_num)
  have hu := jac_left_unit (c.coord.inverse_at.differentiableAt (by norm_num))
    (c.coord.smooth_at.differentiableAt (by norm_num)) c.coord.left_germ
  filter_upwards [(contDiffAt_det (jac_smooth h)).continuousAt.eventually_ne hu.ne_zero,
    h.eventually (by simp), b.param_mem u x] with z hn hz hm
  rw [(b.pair_gram u x).1, (b.pair_gram u x).2]
  exact ⟨isUnit_iff_ne_zero.mpr hn,
    gram_pullback (b := u.localPotential (a.index x)) hz ((u.smooth_at hm).of_le (by norm_num)),
    gram_pullback (b := b.localPotential (a.index x)) hz ((b.smooth_at hm).of_le (by norm_num))⟩

theorem frame_T_center (x : M) : (b.frame u x).T 0 =
    ((u.metric (a.index x) (a.point x))⁻¹ * b.metric (a.index x) (a.point x)).trace := by
  obtain ⟨ha, hg, hb⟩ := (b.frame_metric_germ u x).self_of_nhds
  rw [← (b.coordinates u x).center]
  exact relative_trace_change ha hg hb

/-- The expression in any fixed chart, including charts other than the
one in which the normalizing frame was chosen. -/
theorem frame_T_chart (hi : y ∈ (a.e i).source) :
    (b.frame u (a.e i y)).T 0 = ((u.metric i y)⁻¹ * b.metric i y).trace := by
  have hj := a.mem (a.e i y)
  exact (b.frame_T_center u _).trans
    (relative_trace_change (a.tr_unit hi hj) (u.congruence hi hj) (b.congruence hi hj)).symm

/-- The inverse trace also equals the sum of the direct eigenvalues
in the frame that normalizes u instead of b. -/
theorem frame_T_swap (x : M) :
    ((b.frame u x).T 0).re = Wedge.trace (u.frame b x).a := by
  obtain ⟨ha, hg, hb⟩ := (u.frame_metric_germ b x).self_of_nhds
  rw [b.frame_T_center u x, ← (u.coordinates b x).center, ← relative_trace_change ha hb hg]
  let s := u.frame b x
  change ((s.g₀ s.x)⁻¹ * s.g s.x).trace.re = Wedge.trace s.a
  simp [NormalPair.g₀, NormalPair.g, s.base, s.diag, weights, Wedge.trace]

theorem frame_trace_swap (x : M) :
    Wedge.trace (b.frame u x).w = Wedge.trace (u.frame b x).a := by
  have hv : (b.frame u x).T 0 = (Wedge.trace (b.frame u x).w : ℂ) := (b.frame u x).value
  rw [← b.frame_T_swap u x, hv, Complex.ofReal_re]

/-- The frame centred at x stays fixed as the differentiation point varies. -/
theorem frame_T (x : M) :
    (b.frame u x).T =ᶠ[𝓝 0]
      complexify ((fun z => ((b.frame u z).T 0).re) ∘ b.param u x) := by
  filter_upwards [b.frame_metric_germ u x, b.param_mem u x] with z h hm
  obtain ⟨ha, hg, hb⟩ := h
  have he : (b.frame u x).T z = (b.frame u (b.param u x z)).T 0 :=
    (relative_trace_change ha hg hb).trans (b.frame_T_chart u hm).symm
  exact he.trans (Complex.conj_eq_iff_re.mp
    (b.frame u (b.param u x z)).real_T.self_of_nhds).symm

theorem smooth_frame_T (i : κ) :
    ContDiffOn ℝ 2 ((fun z => ((b.frame u z).T 0).re) ∘ a.e i) (a.e i).source := by
  intro y hy
  have hg : ContDiffAt ℝ 2 (u.metric i) y := contDiff_gram X Y (u.smooth_at hy) (by norm_num)
  have hb : ContDiffAt ℝ 2 (b.metric i) y := contDiff_gram X Y (b.smooth_at hy) (by norm_num)
  have d := contDiff_inv hg (isUnit_iff_ne_zero.mpr (u.positive i y hy).det_pos.ne')
  have t := (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap.contDiff.contDiffAt.comp y
    (d.mul hb)
  refine ((Complex.reCLM.contDiff.contDiffAt.comp y t).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(a.e i).open_source.mem_nhds hy] with z hz
  exact congrArg Complex.re (b.frame_T_chart u hz)

theorem continuous_frame_T : Continuous (fun z => ((b.frame u z).T 0).re) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨i, hi⟩ := a.covers x
  apply ((a.e i).continuousAt_iff_continuousAt_comp_right hi).mpr
  exact (b.smooth_frame_T u i).continuousOn.continuousAt
    ((a.e i).open_source.mem_nhds ((a.e i).map_target hi))

end Kahler.ComplexCover.Potential
