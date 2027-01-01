module

public import Kahler.CoverResolvent
import Kahler.Mollify
import Kahler.UpperClassical
import Mathlib.Tactic.FunProp

/-! # Simultaneous approximation of chart Laplacians

There is no uniform inverse metric bound assumed on an entire chart.
First fix a compact neighborhood of the original support. On this
neighborhood, continuity in the real Hessian suffices for every member
of a finite family of metrics.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Set Metric Filter ComplexCoordinates ComplexHessian MatrixCalculus
open PotentialChart (complexify)
open scoped Topology Matrix.Norms.Operator ComplexOrder ContDiff

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {J : Type*} [Fintype J]

local notation "E" => ι → ℂ
local notation "Hess" => (ι → ℂ) →L[ℝ] (ι → ℂ) →L[ℝ] ℝ

/-- Trace a scalar function given in the coordinates themselves. -/
def Potential.localLap (g : a.Potential) (i : κ) (f : E → ℝ) (y : E) : ℝ :=
  ((g.metric i y)⁻¹ * gram X Y (complexify f) y).trace.re

private def fromSecond (D : Hess) : Matrix ι ι ℂ :=
  Matrix.of fun i j =>
    (((D (X i) (X j) : ℂ) + Complex.I * D (X i) (Y j)) / 2 -
      Complex.I * (((D (Y i) (X j) : ℂ) + Complex.I * D (Y i) (Y j)) / 2)) / 2

private theorem fromSecond_cont : Continuous (fromSecond (ι := ι)) := by
  refine continuous_matrix fun i j => ?_
  simp only [fromSecond, Matrix.of_apply]
  fun_prop

private theorem gram_eq_fromSecond {f : E → ℝ} (hf : ContDiff ℝ 2 f) (y : E) :
    gram X Y (complexify f) y = fromSecond (fderiv ℝ (fderiv ℝ f) y) := by
  ext i j : 1
  simp only [gram, Matrix.of_apply, ComplexHessian.metric, dz, fromSecond,
    fderiv_dbar_real hf.contDiffAt]

private theorem compact_control {A F : Type*} [TopologicalSpace A] [TopologicalSpace F]
    [AddCommGroup F] [IsTopologicalAddGroup F]
    {K : Set A} (hk : IsCompact K) {D : A → F} (dc : Continuous D) (op : J → A × F → ℝ)
    (cont : ∀ j y, y ∈ K → ContinuousAt (op j) (y,D y)) {ε : ℝ} (he : 0 < ε) :
    ∃ W ∈ 𝓝 (0 : F), ∀ y ∈ K, ∀ v, v - D y ∈ W →
      ∀ j, |op j (y,v) - op j (y,D y)| ≤ ε := by
  let error (j : J) (p : A × F) := op j (p.1,D p.1 + p.2) - op j (p.1,D p.1)
  let U := {p | ∀ j, |error j p| < ε}
  have inside : K ×ˢ ({0} : Set F) ⊆ interior U := by
    rintro ⟨y,d⟩ ⟨hy,(rfl : d = 0)⟩
    apply mem_interior_iff_mem_nhds.mpr
    refine eventually_all.mpr fun j => ?_
    have c₁ : ContinuousAt (fun p : A × F => (p.1,D p.1 + p.2)) (y,0) :=
      (continuous_fst.prodMk ((dc.comp continuous_fst).add continuous_snd)).continuousAt
    have c₂ : ContinuousAt (fun p : A × F => (p.1,D p.1)) (y,0) :=
      (continuous_fst.prodMk (dc.comp continuous_fst)).continuousAt
    have c : ContinuousAt (error j) (y,0) :=
      ((cont j y hy).comp_of_eq c₁ (by simp)).sub ((cont j y hy).comp_of_eq c₂ rfl)
    exact c.abs.eventually (gt_mem_nhds (by simpa [error] using he))
  obtain ⟨V,W,_,hw,hv,hw₀,bound⟩ :=
    generalized_tube_lemma hk isCompact_singleton isOpen_interior inside
  refine ⟨W,hw.mem_nhds (hw₀ (mem_singleton _)),?_⟩
  intro y hy v near j
  have cmp : |error j (y,v - D y)| < ε :=
    (interior_subset (bound (show (y,v - D y) ∈ V ×ˢ W from ⟨hv hy,near⟩))) j
  simpa only [error, add_sub_cancel] using cmp.le

private def traceSecond (g : a.Potential) (i : κ) (p : E × Hess) :=
  ((g.metric i p.1)⁻¹ * fromSecond p.2).trace.re

private theorem traceSecond_cont (g : a.Potential) (i : κ) {y : E}
    (hy : y ∈ (a.e i).source) (D : Hess) : ContinuousAt (traceSecond g i) (y,D) := by
  have inv : ContinuousAt (fun z => (g.metric i z)⁻¹) y :=
    (contDiff_inv (contDiff_gram X Y (g.smooth_at hy) (m := 1) (by norm_num))
      (isUnit_iff_ne_zero.mpr (g.metric_det_pos hy).ne')).continuousAt
  have ci := inv.comp_of_eq (continuousAt_fst (p := (y,D))) rfl
  have tr := continuousAt_trace_re (ci.mul (fromSecond_cont.comp continuous_snd).continuousAt)
  exact tr

private theorem localLap_control (gs : J → a.Potential) (i : κ)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {K : Set E} (hk : IsCompact K)
    (sub : K ⊆ (a.e i).source) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ g : E → ℝ, ContDiff ℝ 2 g → ∀ y ∈ K,
      dist (fderiv ℝ (fderiv ℝ g) y) (fderiv ℝ (fderiv ℝ f) y) ≤ r →
      ∀ j, |(gs j).localLap i g y - (gs j).localLap i f y| ≤ ε := by
  let D := fderiv ℝ (fderiv ℝ f)
  have dc : Continuous D :=
    (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have cont (j : J) (y : E) (hy : y ∈ K) : ContinuousAt (traceSecond (gs j) i) (y,D y) :=
    traceSecond_cont (gs j) i (y := y) (sub hy) (D y)
  obtain ⟨W,hw,bound⟩ := compact_control (D := D) hk dc
    (fun j => traceSecond (gs j) i) cont he
  obtain ⟨r,hr,hrw⟩ := (nhds_basis_closedBall (x := (0 : Hess))).mem_iff.mp hw
  refine ⟨r,hr,?_⟩
  intro g hg y hy near j
  rw [Potential.localLap, Potential.localLap, gram_eq_fromSecond hg, gram_eq_fromSecond hf]
  refine bound y hy _ (hrw (mem_closedBall.mpr ?_)) j
  exact (dist_zero_right (fderiv ℝ (fderiv ℝ g) y - D y)).trans_le
    ((dist_eq_norm (fderiv ℝ (fderiv ℝ g) y) (D y)).symm.trans_le near)

/-- Mollify a compactly supported local function without leaving the
chart, controlling its value and all the selected traces. -/
theorem approximate_chart_laplacians (gs : J → a.Potential) (i : κ)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f)
    (hi : tsupport f ⊆ (a.e i).source) {ε : ℝ} (he : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ (a.e i).source ∧
      ∀ y, |g y - f y| ≤ ε ∧ ∀ j, |(gs j).localLap i g y - (gs j).localLap i f y| ≤ ε := by
  obtain ⟨ρ,hρ,sub⟩ := hs.isCompact.exists_cthickening_subset_open (a.e i).open_source hi
  have contain := self_subset_thickening hρ (tsupport f)
  have closed := thickening_subset_cthickening ρ (tsupport f)
  obtain ⟨r,hr,control⟩ := localLap_control gs i hf hs.isCompact.cthickening sub he
  obtain ⟨g,hg,hk,supp,near⟩ :=
    approximate_hessian hf hs isOpen_thickening contain (lt_min he hr)
  refine ⟨g,hg,hk,supp.trans (closed.trans sub),fun y => ⟨?_,?_⟩⟩
  · simpa only [Real.dist_eq] using (near y).1.trans (min_le_left _ _)
  by_cases hy : y ∈ cthickening ρ (tsupport f)
  · exact control g (hg.of_le (by simp)) y hy ((near y).2.trans (min_le_right _ _))
  have eg := notMem_tsupport_iff_eventuallyEq.mp (show y ∉ tsupport g from fun h => hy (closed (supp h)))
  have ef := notMem_tsupport_iff_eventuallyEq.mp (show y ∉ tsupport f from fun h => hy (closed (contain h)))
  have eq : complexify g =ᶠ[𝓝 y] complexify f :=
    (eg.trans ef.symm).mono fun _ h => congrArg Complex.ofReal h
  intro j
  rw [Potential.localLap, Potential.localLap, gram_congr _ _ eq, sub_self, abs_zero]
  exact he.le

end Kahler.ComplexCover
