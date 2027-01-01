module

public import Kahler.LinearizedEnergy
public import Kahler.JointCover
public import Kahler.TimeCover
public import Kahler.CoverResolvent
import Mathlib.Tactic.NormNum

/-! # Differentiating a moving complex Laplacian

The test function and the metric can evolve independently. All spatial
derivatives are taken in a fixed chart. The inverse metric contributes
the negative Hessian contraction.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set Filter MatrixCalculus ComplexHessian ComplexCoordinates TimeIntegral
open PotentialChart (complexify smooth_complexify)
open scoped Topology Matrix.Norms.Operator ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {I : Set ℝ} {t : ℝ}
  {g : ℝ → a.Potential} {f : ℝ → M → ℝ} {v : M → ℝ}
  (op : IsOpen I)
  (reg : ∀ i, ContDiffOn ℝ 4 (fun p : ℝ × (ι → ℂ) => (g p.1).v i p.2)
    (I ×ˢ (a.e i).source))
  (test : ∀ i, ContDiffOn ℝ 4 (fun p : ℝ × (ι → ℂ) => f p.1 (a.e i p.2))
    (I ×ˢ (a.e i).source))

/-- Jacobi's formula along a curve of metrics. Constants in the
velocity disappear on taking its complex Hessian. -/
theorem ratio_speed (b : a.Potential)
    (dg : ∀ i y, y ∈ (a.e i).source →
      HasDerivAt (fun s => (g s).metric i y) (a.hessian v i y) t) :
    speed (fun s => b.ratio (g s)) t = (g t).laplacian v := by
  funext x
  have hy := a.point_mem x
  have slit := Complex.mem_slitPlane_iff.mpr
    (.inl (Complex.pos_iff.mp ((g t).metric_det_pos hy)).1)
  have d := (real_log_det_deriv (dg _ _ hy) slit).sub_const
    (Complex.log (b.metric (a.index x) (a.point x)).det).re
  simp only [speed,ratio,logDet,Complex.sub_re]
  exact d.deriv

include op test

omit [DecidableEq ι] in
private theorem test_deriv (ht : t ∈ I) (x : M) :
    HasDerivAt (fun s => f s x) (speed f t x) t := by
  have d := a.time_regular (I := I) (φ := f) (fun i => by
    rw [op.interior_eq]
    exact (test i).of_le (by norm_num))
  exact (d.2.2 t (op.interior_eq.symm ▸ ht) x).hasDerivAt

omit [DecidableEq ι] in
theorem twice_speed (ht : t ∈ I) : a.Twice (speed f t) := by
  intro i y hy
  have hr := (test i).contDiffAt ((op.prod (a.e i).open_source).mem_nhds
    (show (t,y) ∈ _ from ⟨ht,hy⟩))
  apply ContDiffAt.contDiffWithinAt
  refine contDiffAt_velocity (f := fun s z => f s (a.e i z)) hr (by norm_num) ?_
  exact Eventually.of_forall fun z => test_deriv op test ht (a.e i z)

include reg in
theorem joint_moving_laplacian (i : κ) :
    ContDiffOn ℝ 2 (fun p : ℝ × (ι → ℂ) => (g p.1).laplacian (f p.1) (a.e i p.2))
      (I ×ˢ (a.e i).source) := by
  have slices (s : ℝ) (hs : s ∈ I) : a.Twice (f s) := fun j =>
    ((test j).of_le (show (2 : WithTop ℕ∞) ≤ 4 by norm_num)).comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun _ hz => ⟨hs,hz⟩)
  suffices h : ContDiffOn ℝ 2 (fun p : ℝ × (ι → ℂ) => ((g p.1).chartLap (f p.1) i p.2).re)
      (I ×ˢ (a.e i).source) from
    h.congr fun p hp => (g p.1).laplacian_chart (slices _ hp.1) hp.2
  intro p hp
  have nh := (op.prod (a.e i).open_source).mem_nhds hp
  have inv := contDiff_inv ((joint_metric g op reg i).contDiffAt nh)
    (isUnit_iff_ne_zero.mpr ((g p.1).metric_det_pos hp.2).ne')
  have h := joint_gram X Y (u := fun s => complexify (f s ∘ a.e i))
    (t := p.1) (x := p.2) ((smooth_complexify (test i)).contDiffAt nh)
  have trace := (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap.contDiff.contDiffAt.comp p
    (inv.mul h)
  exact (Complex.reCLM.contDiff.contDiffAt.comp p trace).contDiffWithinAt

theorem moving_laplacian_deriv (ht : t ∈ I)
    (dg : ∀ i y, y ∈ (a.e i).source →
      HasDerivAt (fun s => (g s).metric i y) (a.hessian v i y) t) (x : M) :
    HasDerivAt (fun s => (g s).laplacian (f s) x)
      ((g t).laplacian (speed f t) x - (g t).hessianPair v (f t) x) t := by
  let i := a.index x
  have hx : a.point x ∈ (a.e i).source := a.point_mem x
  have nh := (op.prod (a.e i).open_source).mem_nhds
    (show (t,a.point x) ∈ _ from ⟨ht,hx⟩)
  have dh : HasDerivAt (fun s => a.hessian (f s) i (a.point x))
      (a.hessian (speed f t) i (a.point x)) t := by
    refine hasDerivAt_gram X Y (u := fun s => complexify (f s ∘ a.e i))
      (((smooth_complexify (test i)).contDiffAt nh).of_le (by norm_num)) ?_
    exact Eventually.of_forall fun z =>
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (test_deriv op test ht (a.e i z))
  exact relativeReal_deriv (dg i _ hx) dh
    (isUnit_iff_ne_zero.mpr ((g t).metric_det_pos hx).ne')

end Kahler.ComplexCover.Potential
