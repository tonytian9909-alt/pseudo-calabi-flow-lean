module

public import Kahler.CoverHessianTrace
public import Kahler.JointAtlas
import Kahler.CoverParameter
import Kahler.JointCover
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Riemannian heat paths in complex coordinates

The generator is the trace of the Levi-Civita derivative of the gradient.
The equation is required at every positive time. Only continuity is
required at time zero.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set MatrixCalculus ComplexHessian
open PotentialChart (complexify smooth_complexify)
open scoped Manifold ContDiff ComplexOrder Matrix.Norms.Operator
variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X}

/-- A classical solution on positive times only. -/
structure HeatEvolution (k : a.Potential) (u : ℝ → C(X, ℝ)) : Prop where
  smooth :
    letI := a.realAtlas
    ContMDiffOn (ModelWithCorners.prod 𝓘(ℝ) 𝓘(ℝ,ι → ℂ)) 𝓘(ℝ) ∞
      (fun p : ℝ × X => u p.1 p.2) (Ioi 0 ×ˢ univ)
  generator : ∀ t : ℝ, 0 < t → ∀ x, HasDerivAt (fun r => u r x) (k.leviCivitaLaplacian (u t) x) t

/-- A solution continuous up to its prescribed initial value. -/
structure HeatPath (k : a.Potential) (u : ℝ → C(X, ℝ)) : Prop extends k.HeatEvolution u where
  cont : ContinuousOn (fun p : ℝ × X => u p.1 p.2) (Ici 0 ×ˢ univ)

def HeatSolvable (k : a.Potential) : Prop :=
  ∀ f : C(X, ℝ), ∃ u : ℝ → C(X, ℝ), u 0 = f ∧ k.HeatPath u

/-- Two joint derivatives suffice for continuity of the spatial Laplacian.
The metric is fixed and the time interval is arbitrary and open. -/
theorem joint_laplacian (k : a.Potential) {I : Set ℝ} (op : IsOpen I)
    {v : ℝ → X → ℝ}
    (smooth : ∀ i, ContDiffOn ℝ 2 (fun p : ℝ × (ι → ℂ) => v p.1 (a.e i p.2))
      (I ×ˢ (a.e i).source)) :
    (∀ t ∈ I, a.Twice (v t)) ∧
    ContinuousOn (fun p : ℝ × X => k.laplacian (v p.1) p.2) (I ×ˢ univ) := by
  have slices (t : ℝ) (ht : t ∈ I) : a.Twice (v t) :=
    fun i => (smooth i).comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hy => ⟨ht,hy⟩)
  refine ⟨slices,a.time_continuousOn (φ := fun t => k.laplacian (v t)) ?_⟩
  intro i
  let f (t : ℝ) := complexify (v t ∘ a.e i)
  have df : ContDiffOn ℝ (1+1) (Function.uncurry f) (I ×ˢ (a.e i).source) :=
    (smooth_complexify (smooth i)).of_le (by norm_num)
  have fd := df.fderiv_right (a.e i).open_source
  have db (j : ι) : ContDiffOn ℝ (0+1)
      (Function.uncurry fun t => dbar (ComplexCoordinates.X j) (ComplexCoordinates.Y j) (f t))
      (I ×ˢ (a.e i).source) := by
    rw [zero_add]
    exact ((fd.clm_apply contDiffOn_const).add
      (contDiffOn_const.mul (fd.clm_apply contDiffOn_const))).div_const _
  have trace : ContinuousOn (fun p : ℝ × (ι → ℂ) => (k.chartLap (v p.1) i p.2).re)
      (I ×ˢ (a.e i).source) := by
    intro p hp
    have nh := (op.prod (a.e i).open_source).mem_nhds hp
    have gramC : ContDiffAt ℝ 0 (Function.uncurry fun t =>
        gram ComplexCoordinates.X ComplexCoordinates.Y (f t)) p :=
      contDiffAt_entries.mpr fun j l =>
        (joint_dz (ComplexCoordinates.X j) (ComplexCoordinates.Y j)
          (a.e i).open_source (db l)).contDiffAt nh
    have inv : ContinuousAt (fun z => (k.metric i z)⁻¹) p.2 :=
      (contDiff_inv (contDiff_gram ComplexCoordinates.X ComplexCoordinates.Y
        (k.smooth_at hp.2) (m := 1) (by norm_num))
          (isUnit_iff_ne_zero.mpr (k.metric_det_pos hp.2).ne')).continuousAt
    exact (continuousAt_trace_re
      ((inv.comp (continuousAt_snd (p := p))).mul gramC.continuousAt)).continuousWithinAt
  exact trace.congr fun p hp => k.laplacian_chart (slices p.1 hp.1) hp.2

variable {k : a.Potential} {u : ℝ → C(X, ℝ)}

theorem HeatEvolution.inChart (h : k.HeatEvolution u) (i : κ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × (ι → ℂ) => u p.1 (a.e i p.2))
      (Ioi 0 ×ˢ (a.e i).source) :=
  (a.joint_contMDiffOn_iff le_rfl (Ioi 0) (fun p => u p.1 p.2)).mp h.smooth i

theorem HeatEvolution.continuous (h : k.HeatEvolution u) :
    ContinuousOn (fun p : ℝ × X => u p.1 p.2) (Ioi 0 ×ˢ univ) :=
  letI := a.realAtlas
  h.smooth.continuousOn

theorem HeatEvolution.space (h : k.HeatEvolution u) (t : ℝ) (ht : 0 < t) : a.Twice (u t) :=
  (k.joint_laplacian (v := fun r => u r) isOpen_Ioi
    (fun i => (h.inChart i).of_le (by simp))).1 t ht

/-- Convert the real heat equation into complex time units only after
recovering spatial derivatives from joint regularity. -/
theorem HeatEvolution.time (h : k.HeatEvolution u) (t : ℝ) (ht : 0 < t) (x : X) :
    HasDerivAt (fun r => u r x) (2 * k.laplacian (u t) x) t := by
  rw [← k.leviCivitaLaplacian_eq (h.space t ht)]
  exact h.generator t ht x

theorem HeatEvolution.laplace (h : k.HeatEvolution u) :
    ContinuousOn (fun p : ℝ × X => k.laplacian (u p.1) p.2) (Ioi 0 ×ˢ univ) :=
  (k.joint_laplacian (v := fun r => u r) isOpen_Ioi
    (fun i => (h.inChart i).of_le (by simp))).2

end Kahler.ComplexCover.Potential
