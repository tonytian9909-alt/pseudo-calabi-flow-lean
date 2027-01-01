module

public import PCF.CkAlphaEstimate.LocalSystem
public import PCF.W1pEstimate.CoverCriterion
import Mathlib.Tactic.Ring

/-! # The normalized chart equations from a Cheng–Tian cover path

Subtract the value of the pressure at a single point, then subtract the
log determinant of the background metric. The spatially constant term
in the velocity need not be continuous. It cancels from the difference
of two evaluations at a common time.
-/
@[expose] public section
noncomputable section
namespace PCF.ParabolicTheory.Higher
open Kahler ContinuationEstimates ComplexCoordinates ComplexHessian MatrixCalculus
open PotentialChart (complexify smooth_complexify)
open Filter Matrix Set
open scoped ComplexOrder Matrix.Norms.Operator Topology

variable {n : ℕ} {κ M : Type*} [MetricSpace M] {a : ComplexCover (Fin n) κ M}
  {i : κ} {y : Point n} {t m : ℝ} {I J : Set ℝ} {U : Set (Point n)}

def background (b : a.Potential) (i : κ) (y : Point n) :=
  Real.log (b.metric i y).det.re

def adjusted (b : a.Potential) (P : M → ℝ) (o : M) (i : κ) (y : Point n) :=
  P (a.e i y) - background b i y - P o

theorem background_smooth (b : a.Potential) (hy : y ∈ (a.e i).source) :
    ContDiffAt ℝ 2 (background b i) y := by
  refine (Complex.reCLM.contDiff.contDiffAt.comp y
    (b.smooth_logDet hy)).congr_of_eventuallyEq ?_
  filter_upwards [(a.e i).open_source.mem_nhds hy] with z hz
  change _ = (logDet (b.metric i) z).re
  rw [b.logDet_real hz, Complex.ofReal_re]
  rfl

/-- The Ricci trace in a moving normal frame equals the trace in any
fixed chart. No information about the time variation of frames enters. -/
theorem ricci_chart (b u : a.Potential) (hy : y ∈ (a.e i).source) :
    (b.frame u (a.e i y)).traceRicci =
      ((u.metric i y)⁻¹ * b.chartRicci i y).trace.re := by
  let x := a.e i y
  obtain ⟨hu, hg, _⟩ := (b.frame_metric_germ u x).self_of_nhds
  rw [(b.coordinates u x).center] at hg
  have h := relative_trace_change hu hg (b.frame_ricci u x).2
  have hm := a.mem x
  have k := relative_trace_change (a.tr_unit hy hm) (u.congruence hy hm)
    (b.chartRicci_transition hy hm)
  exact congrArg Complex.re (h.trans k.symm)

theorem adjusted_poisson (b u : a.Potential) (P : M → ℝ) (o : M)
    (hp : ∀ j, ContDiffOn ℝ 2 (P ∘ a.e j) (a.e j).source)
    (poisson : ∀ x, u.laplacian P x = m - (b.frame u x).traceRicci)
    (hy : y ∈ (a.e i).source) :
    applyForm (metric (u.v i) y)⁻¹ (adjusted b P o i) y = m := by
  have eq := poisson (a.e i y)
  rw [u.laplacian_chart hp hy, ricci_chart b u hy] at eq
  have he : gram X Y (complexify (adjusted b P o i)) y =
      gram X Y (complexify (P ∘ a.e i)) y + b.chartRicci i y := by
    rw [ComplexCover.Potential.chartRicci, ← sub_eq_add_neg, ← gram_sub _ _
      ((smooth_complexify (hp i)).contDiffAt ((a.e i).open_source.mem_nhds hy))
      (b.smooth_logDet hy)]
    apply gram_congr_const _ _ (c := -(P o : ℂ))
    filter_upwards [(a.e i).open_source.mem_nhds hy] with z hz
    simp only [complexify, adjusted, background, Function.comp_apply, Pi.sub_apply,
      b.logDet_real hz, Complex.ofReal_add, Complex.ofReal_neg, sub_eq_add_neg]
  change ((u.metric i y)⁻¹ * gram X Y (complexify (adjusted b P o i)) y).trace.re = m
  rw [he, mul_add, trace_add, Complex.add_re]
  exact (congrArg (· + ((u.metric i y)⁻¹ * b.chartRicci i y).trace.re) eq).trans
    (sub_add_cancel _ _)

variable {b : a.Potential} {f : CoverPath b} (o : M)

theorem adjusted_velocity (v : f.At t m) (hy : y ∈ (a.e i).source) :
    HasDerivAt (fun s => (f.u s).v i y)
      (Real.log ((f.u t).metric i y).det.re + adjusted b (f.P t) o i y +
        (v.offset + f.P t o)) t := by
  have h := (v.flow (a.e i y)).add_const (b.v i y)
  have he : (fun r => f.φ r (a.e i y) + b.v i y) = fun r => (f.u r).v i y :=
    funext fun r => by rw [← f.represents r i y hy, sub_add_cancel]
  rw [he, CoverPath.F, b.ratio_log _ hy] at h
  convert h using 1
  unfold adjusted background
  ring

private def rate (f : CoverPath b) (i : κ) (z : ℝ × Point n) :=
  fderiv ℝ (fun w : ℝ × Point n => (f.u w.1).v i w.2) z (1,0)

private theorem rate_eq (op : IsOpen I) (d : f.Joint I) (ht : t ∈ I)
    (v : f.At t m) (hy : y ∈ (a.e i).source) :
    rate f i (t,y) - f.F t (a.e i y) = f.P t (a.e i y) + v.offset := by
  have hh := (d i).contDiffAt ((op.prod (a.e i).open_source).mem_nhds
    (show (t,y) ∈ I ×ˢ (a.e i).source from ⟨ht,hy⟩))
  have dh : HasDerivAt (fun s => (s,y)) ((1:ℝ),0) t :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have hd : HasDerivAt (fun s => (f.u s).v i y) (rate f i (t,y)) t :=
    HasFDerivAt.comp_hasDerivAt (l := fun w : ℝ × Point n => (f.u w.1).v i w.2)
      (f := fun s => (s,y)) t (hh.differentiableAt (by norm_num)).hasFDerivAt dh
  rw [hd.unique (adjusted_velocity (a.e i y) v hy), CoverPath.F, b.ratio_log _ hy]
  unfold adjusted background
  ring

/-- Centering is essential. An arbitrary offset in the velocity could
mask a discontinuous spatial constant in the original pressure. -/
theorem adjusted_continuous (op : IsOpen I) (d : f.Joint I)
    (eq : ∀ t ∈ I, Nonempty (f.At t m)) (i : κ) :
    ContinuousOn (Function.uncurry fun t => adjusted b (f.P t) o i)
      (I ×ˢ (a.e i).source) := by
  have h (j : κ) : ContinuousOn
      (fun z : ℝ × Point n => rate f j z - f.F z.1 (a.e j z.2))
      (I ×ˢ (a.e j).source) := by
    have dr := (d j).fderiv_of_isOpen (op.prod (a.e j).open_source) (m := 0) (by norm_num)
    exact (dr.continuousOn.clm_apply continuousOn_const).sub
      (b.joint_ratio f.u op d j).continuousOn
  let z₀ := a.point o
  have fixed := (h (a.index o)).comp
    (s := I ×ˢ (a.e i).source) (f := fun z : ℝ × Point n => (z.1,z₀))
    (continuous_fst.prodMk continuous_const).continuousOn (fun _ hz => ⟨hz.1, a.point_mem o⟩)
  have bg : ContinuousOn (fun z : ℝ × Point n => background b i z.2) (I ×ˢ (a.e i).source) :=
    fun z hz => ((background_smooth b hz.2).continuousAt.comp continuousAt_snd).continuousWithinAt
  refine (((h i).sub fixed).sub bg).congr fun z hz => ?_
  obtain ⟨v⟩ := eq z.1 hz.1
  change adjusted b (f.P z.1) o i z.2 = rate f i (z.1,z.2) - f.F z.1 (a.e i z.2) -
    (rate f (a.index o) (z.1,a.point o) - f.F z.1 (a.e (a.index o) (a.point o))) -
    background b i z.2
  rw [rate_eq op d hz.1 v hz.2, rate_eq op d hz.1 v (a.point_mem o), a.point_eq]
  unfold adjusted
  ring

theorem of_coverPath {R : Range n} (op : IsOpen I) (d : f.Joint I)
    (eq : ∀ t ∈ I, Nonempty (f.At t m)) (times : J ⊆ I)
    (sub : U ⊆ (a.e i).source)
    (frame : ∀ t ∈ J, Slice R U ((f.u t).v i)) :
    Classical R U J m (fun t => (f.u t).v i) (fun t => adjusted b (f.P t) o i) where
  slice := frame
  continuous := (d i).continuousOn.mono (prod_mono times sub)
  coefficients := (ComplexCover.Potential.joint_metric f.u op d i).continuousOn.mono
    (prod_mono times sub)
  source := (adjusted_continuous o op d eq i).mono (prod_mono times sub)
  pressure t ht y hy := by
    obtain ⟨v⟩ := eq t (times ht)
    have h := ((v.pressure i).of_le (show (2:WithTop ℕ∞) ≤ 3 by norm_num)).contDiffAt
      ((a.e i).open_source.mem_nhds (sub hy))
    exact (h.sub (background_smooth b (sub hy))).sub contDiffAt_const
  poisson t ht y hy := by
    obtain ⟨v⟩ := eq t (times ht)
    exact adjusted_poisson b (f.u t) (f.P t) o
      (fun j => (v.pressure j).of_le (by norm_num)) v.poisson_background (sub hy)
  time t ht := by
    obtain ⟨v⟩ := eq t (times ht)
    exact ⟨v.offset + f.P t o, fun _ hy => adjusted_velocity o v (sub hy)⟩

open MeasureTheory Metric

theorem background_bound [Finite κ] (b : a.Potential)
    (charts : ∀ i, closedBall 0 2 ⊆ (a.e i).source) :
    ∃ C : ℝ, ∀ i, ∀ y ∈ ball 0 2, |background b i y| ≤ C := by
  have h (i : κ) : ∃ C : ℝ, ∀ y ∈ closedBall 0 2, ‖background b i y‖ ≤ C :=
    (isCompact_closedBall _ _).exists_bound_of_continuousOn
      (fun _ hy => (background_smooth b (charts i hy)).continuousAt.continuousWithinAt)
  choose C bound using h
  obtain ⟨D, hd⟩ := (finite_range C).bddAbove
  exact ⟨D, fun i y hy => (bound i y (ball_subset_closedBall hy)).trans (hd (mem_range_self i))⟩

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (w : a.Partition) (ν : Measure (Point n)) [ν.IsAddHaarMeasure]

theorem adjusted_bound [Nonempty M] (hp : UniformMovingPoincare (b.energyFamily w ν))
    (hs : UniformMovingSobolev n (b.energyFamily w ν))
    (charts : ∀ i, closedBall 0 2 ⊆ (a.e i).source) (m B : ℝ) :
    ∃ D : ℝ, ∀ f : CoverPath b, ∀ t, f.At t m →
      (∀ x, |f.F t x| ≤ B) → ∀ i, ∀ y ∈ ball 0 2, |adjusted b (f.P t) o i y| ≤ D := by
  obtain ⟨C, bg⟩ := background_bound b charts
  obtain ⟨g, hb, hm, ready⟩ := CoverPath.prepare w ν hp hs (le_max_right B 0) m
  subst m
  refine ⟨g.P₀ + C, ?_⟩
  intro f t v hf i y hy
  have h := (ready.oscillation f t v
    (fun x => (hf x).trans (hb ▸ le_max_left B 0)) (a.e i y) o).2
  rw [adjusted, sub_right_comm]
  have nonneg : 0 ≤ g.b.B := by rw [hb]; exact le_max_right _ _
  exact (abs_sub _ _).trans (add_le_add ((le_add_of_nonneg_right nonneg).trans h) (bg i y hy))

end PCF.ParabolicTheory.Higher
