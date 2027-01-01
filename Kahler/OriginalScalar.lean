module

public import Kahler.LocalKahler
public import Kahler.ScalarSymmetry
import Kahler.Energy.CoverAubinDensity
import Mathlib.Tactic.NormNum

/-! # Scalar curvature and the complex Laplacian in the original atlas

A finite collection of restrictions carries the local potentials. Traces
can still be computed directly in every original chart, including charts
not chosen in the finite subcover.
-/

@[expose] public section
namespace Kahler.ComplexCover.Form.LocallyKahler
open Matrix ComplexCoordinates ComplexHessian MatrixCalculus
open scoped ContDiff ComplexOrder Matrix.Norms.Operator

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {G : a.Form} (h : G.LocallyKahler)

include h in
theorem coeff_smooth (i : κ) : ContDiffOn ℝ ∞ (G.coeff i) (a.e i).source :=
  h.primitive.smooth i

variable [CompactSpace M] {H : a.Form} {u : h.atlas.Potential}
  {l : κ} {y : ι → ℂ}

/-- Recover any metric represented on the finite atlas from the change
of coordinates of its original form. -/
theorem metric_transition
    (eq : ∀ i z, z ∈ (h.atlas.e i).source → u.metric i z = H.coeff (h.old i) z)
    {i : h.centers} (hy : y ∈ (a.e l).source) (hi : a.e l y ∈ (h.atlas.e i).target) :
    H.coeff l y = jac (a.tr l (h.old i)) y * u.metric i (a.tr l (h.old i) y) *
      (jac (a.tr l (h.old i)) y)ᴴ := by
  have src : a.tr l (h.old i) y ∈ (h.atlas.e i).source := (h.atlas.e i).map_target hi
  rw [eq i _ src]
  exact H.change hy (h.target hi)

theorem laplacian_chart
    (eq : ∀ i z, z ∈ (h.atlas.e i).source → u.metric i z = H.coeff (h.old i) z)
    {v : M → ℝ} (reg : a.Twice v) (hy : y ∈ (a.e l).source) :
    u.laplacian v (a.e l y) = ((H.coeff l y)⁻¹ * a.hessian v l y).trace.re := by
  obtain ⟨j, hj⟩ := h.atlas.covers (a.e l y)
  have src : a.tr l (h.old j) y ∈ (h.atlas.e j).source := (h.atlas.e j).map_target hj
  have reg' : h.atlas.Twice v := fun i => (reg (h.old i)).mono fun _ hz => h.mem hz
  have tr := relative_trace_change (a.tr_unit hy (h.target hj)) (h.metric_transition eq hy hj)
    (Potential.hessian_transition reg hy (h.target hj))
  have point : h.atlas.e j (a.tr l (h.old j) y) = a.e l y := (h.atlas.e j).right_inv hj
  rw [← point, u.laplacian_chart reg' src]
  exact congrArg Complex.re tr.symm

theorem scalar_chart (k : H.LocallyKahler)
    (eq : ∀ i z, z ∈ (h.atlas.e i).source → u.metric i z = H.coeff (h.old i) z)
    (hy : y ∈ (a.e l).source) :
    u.scalarCurvature (a.e l y) =
      ((H.coeff l y)⁻¹ * (-gram X Y (logDet (H.coeff l)) y)).trace.re := by
  obtain ⟨j, hj⟩ := h.atlas.covers (a.e l y)
  have src : a.tr l (h.old j) y ∈ (h.atlas.e j).source := (h.atlas.e j).map_target hj
  have smooth : ContDiffAt ℝ 2 (logDet (H.coeff l)) y :=
    contDiff_logDet (((k.coeff_smooth l).contDiffAt
      ((a.e l).open_source.mem_nhds hy)).of_le (by simp))
      (Complex.mem_slitPlane_iff.mpr (.inl (Complex.pos_iff.mp (k.positive l y hy).det_pos).1))
  have ric : -gram X Y (logDet (H.coeff l)) y =
      jac (a.tr l (h.old j)) y * u.chartRicci j (a.tr l (h.old j) y) *
        (jac (a.tr l (h.old j)) y)ᴴ := by
    apply ricci_pullback (f := a.tr l (h.old j))
      ((a.transition l (h.old j) y hy (h.target hj)).of_le (by norm_num))
      (u.smooth_logDet src) smooth
    filter_upwards [(a.e l).open_source.mem_nhds hy,
      ((a.e l).continuousAt hy).eventually ((h.atlas.e j).open_target.mem_nhds hj)] with z hz hw
    exact ⟨a.tr_unit hz (h.target hw), (u.metric_det_pos ((h.atlas.e j).map_target hw)).ne',
      h.metric_transition eq hz hw⟩
  have tr := relative_trace_change (a.tr_unit hy (h.target hj)) (h.metric_transition eq hy hj) ric
  have point : h.atlas.e j (a.tr l (h.old j) y) = a.e l y := (h.atlas.e j).right_inv hj
  rw [← point, Potential.scalarCurvature, u.traceRicci_chart u src]
  exact congrArg Complex.re tr.symm

end Kahler.ComplexCover.Form.LocallyKahler
