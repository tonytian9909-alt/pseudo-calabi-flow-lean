module

public import Kahler.CoverRatio
public import Kahler.ComplexJacobian
public import Kahler.ChartSupport
public import Kahler.VolumeTransfer

/-! # Kähler volume from a complex coordinate cover

A potential determines a local determinant density. On an overlap
the congruence law multiplies that density by the real Jacobian.
An arbitrary fixed Haar normalization therefore gives compatible
chart measures, and their restrictions determine the global volume.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open ComplexCoordinates ComplexHessian MatrixCalculus MeasureTheory Set
open MeasureTheory.Measure
open scoped ENNReal ComplexOrder Matrix.Norms.Operator

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b : a.Potential)

def density (i : κ) (y : ι → ℂ) : ℝ := (b.metric i y).det.re

theorem density_pos (i : κ) (y : ι → ℂ) (hy : y ∈ (a.e i).source) :
    0 < b.density i y :=
  (Complex.pos_iff.mp (b.metric_det_pos hy)).1

theorem continuous_density (i : κ) : ContinuousOn (b.density i) (a.e i).source :=
  fun _ hy => (contDiffAt_det (contDiff_gram X Y (b.smooth_at hy) (m := 2)
    (by norm_num))).continuousAt.re.continuousWithinAt

/-- The transition takes i-coordinates to j-coordinates. -/
theorem density_change {i j : κ} {y : ι → ℂ} (hi : y ∈ (a.e i).source)
    (hj : a.e i y ∈ (a.e j).target) :
    b.density i y = ‖(jac (a.tr i j) y).det‖ ^ 2 * b.density j (a.tr i j y) := by
  rw [density, b.congruence hi hj, det_congruence, Complex.re_ofReal_mul]
  rfl

theorem density_jacobian {i j : κ} {y : ι → ℂ} (hi : y ∈ (a.e i).source)
    (hj : a.e i y ∈ (a.e j).target) :
    b.density i y = |(fderiv ℝ (a.tr i j) y).det| * b.density j (a.tr i j y) := by
  rw [abs_det_fderiv (f := a.tr i j) ((a.transition i j y hi hj).differentiableAt (by norm_num))]
  exact b.density_change hi hj

variable [MeasurableSpace M] [BorelSpace M] (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

theorem compatible : GluedMeasure.Compatible (fun i => (a.e i).target)
    (fun i => chartMeasure ν (a.e i) (b.density i)) := by
  intro i j
  refine chartMeasure_overlap ν _ _ _ _ (fun y hy => ?_) (fun y hy => ?_)
  · exact ((a.transition i j y hy.1 hy.2).differentiableAt (by norm_num)).restrictScalars ℝ
  · exact b.density_jacobian (i := i) (j := j) hy.1 hy.2

variable [Countable κ]

/-- The same Haar measure is used for all charts. No total-mass normalization
or finiteness of individual coordinate domains is required. -/
def volume : Measure M :=
  GluedMeasure.glue (fun i => (a.e i).open_target.measurableSet) a.covers (b.compatible ν)

theorem volume_agrees : GluedMeasure.Agrees (fun i => (a.e i).target)
    (fun i => chartMeasure ν (a.e i) (b.density i)) (b.volume ν) :=
  GluedMeasure.agrees _ _ _

theorem volume_chart (i : κ) :
    (b.volume ν).restrict (a.e i).target = chartMeasure ν (a.e i) (b.density i) :=
  (b.volume_agrees ν i).trans (chartMeasure_restrict_target ν _ _)

theorem volume_apply (i : κ) {s : Set M} (hs : MeasurableSet s) (hi : s ⊆ (a.e i).target) :
    b.volume ν s = ∫⁻ y in (a.e i).source ∩ a.e i ⁻¹' s, ENNReal.ofReal (b.density i y) ∂ν :=
  ((b.volume_agrees ν).apply i hi).trans (chartMeasure_apply ν _ _ hs)

theorem volume_unique {μ : Measure M}
    (h : ∀ i, μ.restrict (a.e i).target = chartMeasure ν (a.e i) (b.density i)) :
    μ = b.volume ν :=
  ((b.volume_agrees ν).unique a.covers
    (fun i => (h i).trans (chartMeasure_restrict_target ν _ _).symm)).symm

theorem volume_locallyFinite : IsLocallyFiniteMeasure (b.volume ν) :=
  (b.volume_agrees ν).locallyFinite a.covers (fun i => (a.e i).open_target)
    (fun i => chartMeasure_finiteAt ν _ _ (b.continuous_density i))

/-- No bound is needed as one approaches the boundary of a chart. -/
theorem volume_finite [CompactSpace M] : IsFiniteMeasure (b.volume ν) := by
  let := b.volume_locallyFinite ν
  exact ⟨isCompact_univ.measure_lt_top⟩

theorem volume_open_pos : (b.volume ν).IsOpenPosMeasure :=
  (b.volume_agrees ν).openPos a.covers (fun i => (a.e i).open_target)
    (fun i => chartMeasure_pos ν _ _ (b.continuous_density i) (b.density_pos i))

/-- A chartwise density ratio determines the global change of measure. -/
theorem volume_eq_withDensity (u : a.Potential) {F : M → ℝ} (hF : Measurable F)
    (he : ∀ i y, y ∈ (a.e i).source →
      u.density i y = Real.exp (F (a.e i y)) * b.density i y) :
    u.volume ν = (b.volume ν).withDensity (fun x => ENNReal.ofReal (Real.exp (F x))) := by
  refine (u.volume_unique ν fun i => ?_).symm
  have hs := (a.e i).open_source.measurableSet
  exact restrict_map_density hs ((a.e i).continuousOn.aemeasurable hs) hF
    ((b.continuous_density i).aemeasurable hs) (b.volume_chart ν i) (he i)

/-- With the same Haar normalization, the global multiplier taking the
reference volume to the moving volume is the exponential of F. -/
theorem volume_ratio (u : a.Potential) :
    u.volume ν = (b.volume ν).withDensity (fun x => ENNReal.ofReal (Real.exp (b.ratio u x))) :=
  b.volume_eq_withDensity ν u (b.continuous_ratio u).measurable
    (fun _ _ hi => (b.exp_ratio_mul u hi).symm)

/-- Scaling the Haar measure scales every glued potential volume by
the same factor, independently of the potentials. -/
theorem volume_smul (c : ℝ≥0∞) [(c • ν).IsAddHaarMeasure] :
    b.volume (c • ν) = c • b.volume ν := by
  refine (b.volume_unique (c • ν) fun i => ?_).symm
  rw [Measure.restrict_smul, b.volume_chart ν i]
  ext S hs
  rw [_root_.smul_apply, chartMeasure_apply ν _ _ hs, chartMeasure_apply (c • ν) _ _ hs,
    Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]

end Kahler.ComplexCover.Potential
