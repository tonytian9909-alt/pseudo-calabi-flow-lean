module

public import Kahler.LinearizedTest
public import Kahler.Energy.CoverAubinDensity
public import Kahler.JointBoundary
import Mathlib.Tactic.NormNum

/-! # First variation of Ricci and scalar curvature

Keep one chart fixed in time. The logarithmic determinant contributes
the negative Hessian of the Laplacian of the velocity. Differentiating
the inverse metric contributes the second term in the scalar variation.
No evolution equation or normalization is imposed on the curve.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set Filter ComplexCoordinates ComplexHessian MatrixCalculus
open PotentialChart (complexify smooth_complexify)
open scoped Matrix.Norms.Operator Topology ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {u : ℝ → a.Potential} {t : ℝ} {i : κ} {y : ι → ℂ}

/-- Joint regularity of the metric in one chart, at any order. -/
theorem joint_metric_order {I : Set ℝ} {m : WithTop ℕ∞} (hI : IsOpen I)
    (reg : ContDiffOn ℝ (m + 2) (fun z : ℝ × (ι → ℂ) => (u z.1).v i z.2)
      (I ×ˢ (a.e i).source)) :
    ContDiffOn ℝ m (fun z : ℝ × (ι → ℂ) => (u z.1).metric i z.2)
      (I ×ˢ (a.e i).source) := by
  have h : ContDiffOn ℝ (m + 1 + 1) (Function.uncurry fun s => (u s).localPotential i)
      (I ×ˢ (a.e i).source) :=
    (smooth_complexify reg).of_le (by rw [add_assoc, one_add_one_eq_two])
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  refine contDiffAt_entries.mpr fun j k => ?_
  have d := joint_dbar_on (X k) (Y k) (a.e i).open_source h
  exact (joint_dz (X j) (Y j) (a.e i).open_source d).contDiffAt
    ((hI.prod (a.e i).open_source).mem_nhds hz)

/-- Variation of the Ricci form in a fixed chart. -/
theorem chartRicci_deriv {v : M → ℝ} (hy : y ∈ (a.e i).source)
    (reg : ContDiffAt ℝ 3 (fun z : ℝ × (ι → ℂ) => (u z.1).metric i z.2) (t,y))
    (hv : ∀ j, ContDiffOn ℝ 2 (v ∘ a.e j) (a.e j).source)
    (dg : ∀ z ∈ (a.e i).source,
      HasDerivAt (fun s => (u s).metric i z) (a.hessian v i z) t) :
    HasDerivAt (fun s => (u s).chartRicci i y)
      (-a.hessian ((u t).laplacian v) i y) t := by
  have slit {z} (hz : z ∈ (a.e i).source) : ((u t).metric i z).det ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (.inl (Complex.pos_iff.mp ((u t).metric_det_pos hz)).1)
  have h : ContDiffAt ℝ 3 (Function.uncurry fun s => logDet ((u s).metric i)) (t,y) :=
    contDiff_logDet reg (slit hy)
  refine (hasDerivAt_gram X Y h (v := complexify ((u t).laplacian v ∘ a.e i)) ?_).neg
  filter_upwards [(a.e i).open_source.mem_nhds hy] with z hz
  have dd := (det_hasDerivAt (dg z hz)
    (isUnit_iff_ne_zero.mpr ((u t).metric_det_pos hz).ne')).clog_real (slit hz)
  rw [mul_div_cancel_left₀ _ (Complex.slitPlane_ne_zero (slit hz))] at dd
  change HasDerivAt _ (((u t).laplacian v (a.e i z)) : ℂ) _
  rw [← (u t).chartLap_eq hv hz]
  exact dd

/-- The first variation of the scalar curvature in the complex Laplacian
convention, with both contractions taken in the moving metric. -/
theorem scalar_deriv (v : a.Test4)
    (reg : ∀ i y, y ∈ (a.e i).source →
      ContDiffAt ℝ 3 (fun z : ℝ × (ι → ℂ) => (u z.1).metric i z.2) (t,y))
    (dg : ∀ i y, y ∈ (a.e i).source →
      HasDerivAt (fun s => (u s).metric i y) (a.hessian v.val i y) t) (x : M) :
    HasDerivAt (fun s => ((u s).frame (u s) x).traceRicci)
      (-((u t).laplacian ((u t).laplacian v.val) x) -
        (Form.ricci (u t)).contractTest (u t) v x) t := by
  have hy := a.point_mem x
  have hv (j : κ) : ContDiffOn ℝ 2 (v.val ∘ a.e j) (a.e j).source :=
    (v.property j).of_le (by norm_num)
  have dr := chartRicci_deriv hy (reg _ _ hy) hv (dg _)
  have d := relativeReal_deriv (dg _ _ hy) dr
    (isUnit_iff_ne_zero.mpr ((u t).metric_det_pos hy).ne')
  have e (s : ℝ) := (u s).traceRicci_chart (u s) hy
  simp only [point_eq] at e
  simp_rw [e]
  rw [relativePair_comm, relativeReal, Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re] at d
  exact d

end Kahler.ComplexCover.Potential
