module

public import Kahler.AtlasFamily
public import Kahler.LinearizedEnergy
public import Kahler.VelocityDefect
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! # Joint continuity of complex Hessian contractions

For a topological parameter space, use spatial derivatives on the open
unit balls to raise a Hessian index. A trace gives the Laplacian and a
trace of the product gives the mixed Hessian contraction. Inversion
requires positivity only at the point under consideration.
-/
@[expose] public section
namespace Kahler
open Set Metric Filter ComplexHessian MatrixCalculus
open scoped Topology Matrix.Norms.Operator ComplexOrder

variable {A I M κ : Type*} [TopologicalSpace A] [Fintype I] [DecidableEq I]
  [TopologicalSpace M] {a : ComplexCover I κ M} {D : Set A}
local notation "W" => (I → ℂ)

/-- The spatial complex Hessian depends jointly on the parameter and
the chart point, including at parameters outside the dense set. -/
theorem BallFamily.continuousAt_gram {f : A → W → ℝ} (h : BallFamily D f)
    (p : A) {z : W} (hz : z ∈ ball 0 1) :
    ContinuousAt (fun q : A × W => gram ComplexCoordinates.X ComplexCoordinates.Y
      (PotentialChart.complexify (f q.1)) q.2) (p,z) := by
  refine (fromRealSecond.continuous.continuousAt.comp (h.deriv.deriv.joint p hz)).congr ?_
  filter_upwards [continuousAt_snd.eventually (isOpen_ball.eventually_mem hz)] with q hq
  exact (gram_eq_fromRealSecond (((h.regular q.1).contDiffAt
    (isOpen_ball.mem_nhds hq)).of_le (by simp))).symm

private theorem continuousAt_raise {G D : A → Matrix I I ℂ} {q : A}
    (g : ContinuousAt G q) (d : ContinuousAt D q) (h : IsUnit (G q).det) :
    ContinuousAt (fun r => (G r)⁻¹ * D r) q := by
  have inv := contDiff_inv (g := id) (n := 1) contDiffAt_id h
  exact (inv.continuousAt.comp (f := G) g).mul d

namespace ComplexCover.UnitAtlas

variable (atlas : a.UnitAtlas) {b : A → a.Potential} {v w : A → M → ℝ}
include atlas

omit [DecidableEq I] in
/-- Local representatives need only be continuous on the balls that cover the base. -/
theorem continuous_of_ball {Z : Type*} [TopologicalSpace Z] {F : A × M → Z}
    (G : κ → A × W → Z)
    (reg : ∀ i p z, z ∈ ball 0 1 → ContinuousAt (G i) (p,z))
    (eq : ∀ i p z, z ∈ (a.e i).source → F (p,a.e i z) = G i (p,z)) :
    Continuous F := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨p,x⟩
  obtain ⟨i,z,hz,rfl⟩ := atlas.cover x
  let e := (OpenPartialHomeomorph.refl A).prod (a.e i)
  have src : (p,z) ∈ e.source := ⟨mem_univ _,atlas.inside i (ball_subset_closedBall hz)⟩
  change ContinuousAt F (e (p,z))
  rw [e.continuousAt_iff_continuousAt_comp_right (e.map_source src), e.left_inv src]
  refine (reg i p z hz).congr ?_
  filter_upwards [e.open_source.mem_nhds src] with q hq
  exact (eq i q.1 q.2 hq.2).symm

variable (fam : ∀ i, BallFamily D (fun p => (b p).v i))
include fam

/-- A fixed metric k measures the trace of the family b. -/
theorem continuous_trace_fixed (k : a.Potential) :
    Continuous (fun q : A × M => Wedge.trace ((b q.1).frame k q.2).w) := by
  refine atlas.continuous_of_ball
    (fun i q => ((k.metric i q.2)⁻¹ * (b q.1).metric i q.2).trace.re) ?_ ?_
  · intro i p z hz
    have hy := atlas.inside i (ball_subset_closedBall hz)
    have cg := ((Form.metric k).cont i).continuousAt ((a.e i).open_source.mem_nhds hy)
    exact continuousAt_trace_re (continuousAt_raise (cg.comp continuousAt_snd)
      ((fam i).continuousAt_gram p hz) (isUnit_iff_ne_zero.mpr (k.metric_det_pos hy).ne'))
  · intro i p z hz
    exact congrArg Complex.re (((b p).frame k (a.e i z)).value.symm.trans
      ((b p).frame_T_chart k hz))

/-- This test is fixed and needs only two spatial derivatives. -/
theorem continuous_fixed_laplacian {f : M → ℝ} (hf : a.Twice f) :
    Continuous (fun q : A × M => (b q.1).laplacian f q.2) := by
  refine atlas.continuous_of_ball
    (fun i q => ((b q.1).chartLap f i q.2).re) ?_ (fun _ _ _ hz => (b _).laplacian_chart hf hz)
  intro i p z hz
  have hy := atlas.inside i (ball_subset_closedBall hz)
  have ch := ((Form.hess f hf).cont i).continuousAt ((a.e i).open_source.mem_nhds hy)
  have c : ContinuousAt (fun q : A × W => (Form.hess f hf).coeff i q.2) (p,z) :=
    ch.comp (f := Prod.snd) continuousAt_snd
  exact continuousAt_trace_re (continuousAt_raise ((fam i).continuousAt_gram p hz)
    c (isUnit_iff_ne_zero.mpr ((b p).metric_det_pos hy).ne'))

variable (test : ∀ i, BallFamily D (fun p => a.localScalar (v p) i))
include test

theorem continuousAt_raisedHessian (i : κ) (p : A) {z : W} (hz : z ∈ ball 0 1) :
    ContinuousAt (fun q : A × W => ((b q.1).metric i q.2)⁻¹ *
      a.hessian (v q.1) i q.2) (p,z) := by
  have cg : ContinuousAt (fun q : A × W => (b q.1).metric i q.2) (p,z) :=
    (fam i).continuousAt_gram p hz
  have ch : ContinuousAt (fun q : A × W => a.hessian (v q.1) i q.2) (p,z) :=
    (test i).continuousAt_gram p hz
  exact continuousAt_raise cg ch (isUnit_iff_ne_zero.mpr
    ((b p).metric_det_pos (atlas.inside i (ball_subset_closedBall hz))).ne')

theorem continuous_laplacian :
    Continuous (fun q : A × M => (b q.1).laplacian (v q.1) q.2) := by
  refine atlas.continuous_of_ball
    (fun i q => ((b q.1).chartLap (v q.1) i q.2).re)
    (fun i p _ hz => continuousAt_trace_re (atlas.continuousAt_raisedHessian fam test i p hz)) ?_
  intro i p z hz
  exact (b p).laplacian_chart (fun j => (atlas.smooth_of_family test p j).of_le (by simp)) hz

theorem continuous_hessianPair (other : ∀ i, BallFamily D (fun p => a.localScalar (w p) i)) :
    Continuous (fun q : A × M => (b q.1).hessianPair (v q.1) (w q.1) q.2) := by
  refine atlas.continuous_of_ball (fun i q => relativePair ((b q.1).metric i q.2)
    (a.hessian (v q.1) i q.2) (a.hessian (w q.1) i q.2)) ?_ ?_
  · intro i p z hz
    have c := continuousAt_trace_re ((atlas.continuousAt_raisedHessian fam test i p hz).mul
      (atlas.continuousAt_raisedHessian fam other i p hz))
    simpa only [relativePair, Pi.mul_apply, mul_assoc] using c
  · intro i p z hz
    let H := Form.hess (v p) (fun j => (atlas.smooth_of_family test p j).of_le (by simp))
    let K := Form.hess (w p) (fun j => (atlas.smooth_of_family other p j).of_le (by simp))
    exact H.contraction_chart K (b p) hz

theorem continuous_hessianDefect [CompactSpace M] :
    Continuous (fun p => (b p).hessianDefect (v p)) :=
  Potential.continuous_hessianDefect b v
    (atlas.continuous_hessianPair fam test test) (atlas.continuous_laplacian fam test)

end ComplexCover.UnitAtlas
end Kahler
