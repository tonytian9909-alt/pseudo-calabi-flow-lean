module

public import Kahler.CoverRicciShiftBounds
public import Kahler.CoverSegment
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Shifting a metric by a fixed Ricci form

For fixed b the local correction is −t log det b. Its Hessian is
t Ric(b), which transforms tensorially. The same correction at both
ends of a segment preserves the global potential difference. All
neighborhoods of zero below are uniform in the chart and its point.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Filter Set MatrixCalculus ComplexHessian ComplexCoordinates
open PotentialChart (complexify smooth_complexify)
open scoped Topology ComplexOrder Matrix.Norms.Operator

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b u v : a.Potential) {i j : κ} {y : ι → ℂ}

def logVolume (i : κ) (y : ι → ℂ) := Real.log (b.metric i y).det.re

/-- Regularity of the fixed Ricci potential, independent of the moving metrics. -/
def RegularLogVolume : Prop := ∀ i, ContDiffOn ℝ 4 (b.logVolume i) (a.e i).source

theorem regularLogVolume_of_six (hb : ∀ i, ContDiffOn ℝ 6 (b.v i) (a.e i).source) :
    b.RegularLogVolume := by
  intro i y hy
  have h : ContDiffAt ℝ 4 (logDet (b.metric i)) y :=
    b.smooth_logDet_of (by norm_num) hy (hb i)
  refine ((Complex.reCLM.contDiff.contDiffAt.comp y h).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(a.e i).open_source.mem_nhds hy] with z hz
  exact congrArg Complex.re (b.logDet_real hz).symm

theorem logVolume_germ (hy : y ∈ (a.e i).source) :
    complexify (b.logVolume i) =ᶠ[𝓝 y] logDet (b.metric i) := by
  filter_upwards [(a.e i).open_source.mem_nhds hy] with z hz
  exact (b.logDet_real hz).symm

def ricciShiftValue (t : ℝ) (i : κ) (y : ι → ℂ) := u.v i y - t * b.logVolume i y

theorem smooth_ricciShiftValue (t : ℝ) (hb : b.RegularLogVolume) (i : κ) :
    ContDiffOn ℝ 4 (b.ricciShiftValue u t i) (a.e i).source :=
  (u.smooth i).sub (contDiffOn_const.mul (hb i))

/-- This local identity only needs the original C⁴ potentials, and
does not assume positivity of the new matrix. -/
theorem ricciShift_gram (t : ℝ) (hy : y ∈ (a.e i).source) :
    gram X Y (complexify (b.ricciShiftValue u t i)) y =
      u.metric i y + t • b.chartRicci i y := by
  have h := gram_real_linear X Y 1 (-t) ((u.smooth_at hy).of_le (by norm_num))
    ((b.smooth_logDet hy).congr_of_eventuallyEq (b.logVolume_germ hy))
  simp only [one_mul, neg_mul, ← sub_eq_add_neg, one_smul, neg_smul,
    gram_congr X Y (b.logVolume_germ hy)] at h
  unfold chartRicci
  rw [smul_neg]
  exact h

/-- The two tensor transformation laws imply the pluriharmonic overlap
condition, without choosing branches of the logarithm of the Jacobian. -/
theorem ricciShift_gauge (t : ℝ) (hb : b.RegularLogVolume)
    (hi : y ∈ (a.e i).source) (hj : a.e i y ∈ (a.e j).target) :
    gram X Y (complexify (b.ricciShiftValue u t i) -
      complexify (b.ricciShiftValue u t j) ∘ a.tr i j) y = 0 := by
  have c {k : κ} {z : ι → ℂ} (hz : z ∈ (a.e k).source) :
      ContDiffAt ℝ 2 (complexify (b.ricciShiftValue u t k)) z :=
    ((smooth_complexify (b.smooth_ricciShiftValue u t hb k)).contDiffAt
      ((a.e k).open_source.mem_nhds hz)).of_le (by norm_num)
  have ht : ContDiffAt ℂ 2 (a.tr i j) y := (a.transition i j y hi hj).of_le (by norm_num)
  have cj := c (a.tr_mem hj)
  rw [gram_sub X Y (c hi) (cj.comp y (ht.restrict_scalars ℝ)),
    gram_pullback ht cj, b.ricciShift_gram u t hi, b.ricciShift_gram u t (a.tr_mem hj),
    u.congruence hi hj, b.chartRicci_transition hi hj, mul_add, add_mul,
    Matrix.mul_smul, Matrix.smul_mul, sub_self]

def ricciShiftOn (t : ℝ) (hb : b.RegularLogVolume) (hp : b.RicciPositive u t) : a.Potential where
  v := b.ricciShiftValue u t
  smooth := b.smooth_ricciShiftValue u t hb
  positive i y hy := by rw [b.ricciShift_gram _ _ hy]; exact hp i y hy
  gauge i j y hi hj := b.ricciShift_gauge u t hb hi hj

open Classical in
/-- The total extension returns u off the admissible set. Only the
germ at zero is used for differentiating volume identities. -/
def ricciShift (t : ℝ) : a.Potential :=
  if h : b.RegularLogVolume ∧ b.RicciPositive u t then b.ricciShiftOn u t h.1 h.2 else u

theorem ricciShift_of_not_admissible {t : ℝ} (h : ¬(b.RegularLogVolume ∧ b.RicciPositive u t)) :
    b.ricciShift u t = u := by rw [ricciShift, dite_eq_right h]

theorem ricciShift_v_of_pos {t : ℝ} (hb : b.RegularLogVolume) (hp : b.RicciPositive u t)
    (i : κ) (y : ι → ℂ) :
    (b.ricciShift u t).v i y = u.v i y - t * Real.log (b.metric i y).det.re := by
  rw [ricciShift, dite_eq_left ⟨hb, hp⟩]
  rfl

theorem ricciShift_metric_of_pos {t : ℝ} (hb : b.RegularLogVolume) (hp : b.RicciPositive u t)
    (hy : y ∈ (a.e i).source) :
    (b.ricciShift u t).metric i y = u.metric i y + t • b.chartRicci i y := by
  rw [ricciShift, dite_eq_left ⟨hb, hp⟩]
  exact b.ricciShift_gram u t hy

@[simp] theorem ricciShift_zero : b.ricciShift u 0 = u := by
  apply eq_of_v
  by_cases h : b.RegularLogVolume ∧ b.RicciPositive u 0
  · funext i z
    rw [b.ricciShift_v_of_pos u h.1 h.2, zero_mul, sub_zero]
  rw [b.ricciShift_of_not_admissible u h]

variable [CompactSpace M]

theorem ricciShift_v (hb : b.RegularLogVolume) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i y,
      (b.ricciShift u t).v i y = u.v i y - t * Real.log (b.metric i y).det.re :=
  (b.eventually_ricciPositive u).mono fun _ ht => b.ricciShift_v_of_pos u hb ht

theorem ricciShift_metric (hb : b.RegularLogVolume) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i y, y ∈ (a.e i).source →
      (b.ricciShift u t).metric i y = u.metric i y + t • b.chartRicci i y :=
  (b.eventually_ricciPositive u).mono fun _ ht _ _ => b.ricciShift_metric_of_pos u hb ht

variable {u v} in
theorem Represents.ricciShift {φ : M → ℝ} (h : u.Represents v φ) (hb : b.RegularLogVolume) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (b.ricciShift u t).Represents (b.ricciShift v t) φ := by
  filter_upwards [b.ricciShift_v u hb, b.ricciShift_v v hb] with t hu hv
  intro i y hy
  rw [hu, hv, sub_sub_sub_cancel_right, h i y hy]

theorem ricciShift_segment_metric (hb : b.RegularLogVolume) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ r ∈ Icc (0 : ℝ) 1, ∀ i y, y ∈ (a.e i).source →
      ((b.ricciShift u t).segment (b.ricciShift v t) r).metric i y =
        (u.segment v r).metric i y + t • b.chartRicci i y := by
  filter_upwards [b.ricciShift_metric u hb, b.ricciShift_metric v hb] with t hu hv
  intro r hr i y hy
  rw [segment_metric _ _ hr hy, segment_metric u v hr hy, hu i y hy, hv i y hy,
    add_sub_add_right_eq_sub, add_right_comm]

/-- Shifting commutes with the entire positive segment, with a single
neighborhood of zero determined by its two endpoints. -/
theorem ricciShift_segment (hb : b.RegularLogVolume) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ r ∈ Icc (0 : ℝ) 1,
      (b.ricciShift u t).segment (b.ricciShift v t) r = b.ricciShift (u.segment v r) t := by
  filter_upwards [b.ricciShift_segment_metric u v hb, b.ricciShift_v u hb,
    b.ricciShift_v v hb] with t hg hu hv
  intro r hr
  have hp : b.RicciPositive (u.segment v r) t := by
    intro i y hy
    rw [← hg r hr i y hy]
    exact ((b.ricciShift u t).segment (b.ricciShift v t) r).positive i y hy
  apply eq_of_v
  funext i y
  simp only [b.ricciShift_v_of_pos _ hb hp, segment_v _ _ hr, hu, hv]
  ring

end Kahler.ComplexCover.Potential
