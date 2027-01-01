module

public import Kahler.CoverGreen
public import Kahler.CoverParameter
public import Kahler.CoverSegment
public import Kahler.Density
import Mathlib.Tactic.NormNum

/-! # Total volume of potentials in a fixed Kähler class

For any two metrics the density of the convex segment relative to its
first endpoint is C¹ up to the endpoints. If the difference of the
potentials descends to a global function, its Laplacian gives the
logarithmic variation and has zero integral for every interior metric.
No evolution equation or normalization of the Haar measure is used.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Filter Set ComplexHessian ComplexCoordinates MatrixCalculus MeasureTheory TimeIntegral
open scoped Topology ComplexOrder Matrix.Norms.Operator

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b u : a.Potential) {φ : M → ℝ} {r : ℝ}

def segmentDensity (s : ℝ) (x : M) : ℝ := Real.exp (b.ratio (b.segment u s) x)

theorem segmentDensity_chart (i : κ) :
    ContDiffOn ℝ 1 (Function.uncurry fun s y => b.segmentDensity u s (a.e i y))
      (Icc 0 1 ×ˢ (a.e i).source) := by
  let G (v : a.Potential) (p : ℝ × (ι → ℂ)) := v.metric i p.2
  let A (p : ℝ × (ι → ℂ)) := G b p + p.1 • (G u p - G b p)
  suffices h : ContDiffOn ℝ 1 (fun p => (A p).det.re / (G b p).det.re)
      (Icc 0 1 ×ˢ (a.e i).source) by
    refine h.congr fun p hp => ?_
    rw [Function.uncurry_apply_pair, segmentDensity, b.exp_ratio _ hp.2, b.segment_metric u hp.1 hp.2]
  intro p hp
  have hg (v : a.Potential) : ContDiffAt ℝ 1 (G v) p :=
    (contDiff_gram X Y (v.smooth_at hp.2) (m := 1) (by norm_num)).comp p contDiffAt_snd
  have ha : ContDiffAt ℝ 1 A p := (hg b).add (contDiffAt_fst.smul ((hg u).sub (hg b)))
  exact ((Complex.reCLM.contDiff.contDiffAt.comp p (contDiffAt_det ha)).div
    (Complex.reCLM.contDiff.contDiffAt.comp p (contDiffAt_det (hg b)))
    (b.density_pos i _ hp.2).ne').contDiffWithinAt

variable {b u}

/-- Jacobi's formula in a fixed chart, with both factors in the same
Haar normalization. The difference potential is a global function. -/
theorem Represents.segment_deriv (h : b.Represents u φ) (hr : r ∈ Ioo 0 1) (x : M) :
    HasDerivAt (fun s => b.segmentDensity u s x)
      (b.segmentDensity u r x * (b.segment u r).laplacian φ x) r := by
  suffices chart : ∀ i y, y ∈ (a.e i).source →
      HasDerivAt (fun s => b.segmentDensity u s (a.e i y))
        (b.segmentDensity u r (a.e i y) * (b.segment u r).laplacian φ (a.e i y)) r by
    simpa only [point_eq] using chart (a.index x) _ (a.point_mem x)
  intro i y hy
  let v := b.segment u r
  let D := u.metric i y - b.metric i y
  have dh : HasDerivAt (fun s => (b.segment u s).metric i y) D r := by
    have da : HasDerivAt (fun s : ℝ => b.metric i y + s • D) D r := by
      simpa only [one_smul] using! ((hasDerivAt_id' r).smul_const D).const_add (b.metric i y)
    refine da.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
    exact b.segment_metric u (Ioo_subset_Icc_self hs) hy
  have det := det_hasDerivAt dh (isUnit_iff_ne_zero.mpr (v.metric_det_pos hy).ne')
  have lap : ((v.metric i y)⁻¹ * D).trace = (v.laplacian φ (a.e i y) : ℂ) := by
    rw [show D = _ from (h.gram hy).symm]
    exact v.chartLap_eq (fun j => (h.smooth j).of_le (by norm_num)) hy
  have d := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r det).div_const (b.metric i y).det.re
  change HasDerivAt (fun s => ((b.segment u s).metric i y).det.re / (b.metric i y).det.re)
    (((v.metric i y).det * ((v.metric i y)⁻¹ * D).trace).re / (b.metric i y).det.re) r at d
  rw [lap, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    mul_div_right_comm] at d
  simpa only [segmentDensity, b.exp_ratio _ hy, v] using d

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

include w

/-- Total mass depends only on the class. The two volume measures
can have different densities. -/
theorem Represents.mass_real (h : b.Represents u φ) :
    (b.volume ν).real univ = (u.volume ν).real univ := by
  let := b.volume_finite ν
  have ds := b.segmentDensity_chart u
  have cs := a.time_continuousOn (φ := b.segmentDensity u) (fun i => (ds i).continuousOn)
  have reg := a.time_regular (φ := b.segmentDensity u) (I := Icc 0 1)
    (fun i => (ds i).mono (prod_mono interior_subset Subset.rfl))
  rw [interior_Icc] at reg
  have hz (t : ℝ) (ht : t ∈ Ioo 0 1) : (∫ x, speed (b.segmentDensity u) t x ∂b.volume ν) = 0 := by
    have g := (b.segment u t).integral_laplacian w ν
      (f := φ) (fun i => (h.smooth i).of_le (by norm_num))
    rw [b.volume_ratio ν (b.segment u t), integral_exp_density (b.continuous_ratio _)] at g
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) g
    exact (h.segment_deriv ht x).deriv
  have eq := integral_eq_of_speed zero_lt_one cs reg.2.1 reg.2.2 hz
  have mass (t : ℝ) : ((b.segment u t).volume ν).real univ =
      ∫ x, b.segmentDensity u t x ∂b.volume ν := by
    rw [measureReal_exp_density (b.continuous_ratio _) (b.volume_ratio ν _) .univ, setIntegral_univ]
    rfl
  simpa only [segment_zero, segment_one] using (mass 0).trans (eq.trans (mass 1).symm)

theorem Represents.mass (h : b.Represents u φ) : b.volume ν univ = u.volume ν univ := by
  let := b.volume_finite ν
  let := u.volume_finite ν
  exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp (h.mass_real w ν)

end Kahler.ComplexCover.Potential
