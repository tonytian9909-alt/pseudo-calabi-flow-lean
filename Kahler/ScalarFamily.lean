module

public import Kahler.Energy.CoverAubinDensity
public import Kahler.ComplexHessianMap
public import Kahler.BallFamily
public import Kahler.MetricBallNorm
import Kahler.HolderSpaces.JetFamilyComp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NormNum

/-! # Joint continuity of the scalar curvature in an open chart

Only spatial derivatives are taken. The parameter space has no metric
or differentiable structure. The chart formula uses the second through
fourth derivatives of the total potential and pointwise positivity.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Kahler Filter ComplexHessian MatrixCalculus ContinuousLinearMap
open scoped Topology ComplexOrder Matrix.Norms.Operator

variable {A : Type*} [TopologicalSpace A]

private theorem second_postcomp {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : A → W → V} {b : A} {x : W}
    (c : ContinuousAt (fun p : A × W => f p.1 p.2) (b,x))
    (d : ContinuousAt (fun p : A × W => fderiv ℝ (f p.1) p.2) (b,x))
    (e : ContinuousAt (fun p : A × W => fderiv ℝ (fderiv ℝ (f p.1)) p.2) (b,x))
    (reg : ∀ᶠ p : A × W in 𝓝 (b,x), ContDiffAt ℝ 2 (f p.1) p.2)
    {L : V → ℝ} (smooth : ContDiffAt ℝ 2 L (f b x)) :
    ContinuousAt (fun p : A × W => fderiv ℝ (fderiv ℝ (L ∘ f p.1)) p.2) (b,x) := by
  have dl := smooth.fderiv_right (m := 1) (by norm_num)
  have ddl := dl.fderiv_right (m := 0) (by norm_num)
  have left := ((compL ℝ W V ℝ).continuous.continuousAt.comp
    (dl.continuousAt.comp (f := fun p : A × W => f p.1 p.2) c)).clm_comp e
  have right := ((compL ℝ W V ℝ).flip.continuous.continuousAt.comp d).clm_comp
    ((ddl.continuousAt.comp (f := fun p : A × W => f p.1 p.2) c).clm_comp d)
  refine (left.add right).congr ?_
  filter_upwards [reg, c.eventually (smooth.eventually (by simp))] with p hp hL
  exact (Little.second_comp hL hp).symm

variable {I M κ : Type*} [Fintype I] [DecidableEq I] [TopologicalSpace M]
  {a : ComplexCover I κ M}
local notation "W" => (I → ℂ)
local notation "Hess" => (W →L[ℝ] W →L[ℝ] ℝ)
local instance : NormedAddCommGroup Hess := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ Hess := ContinuousLinearMap.toNormedSpace

/-- The Hessian in the selected chart, with no choice of normal frame. -/
def localSecond (v : a.Potential) (i : κ) := fderiv ℝ (fderiv ℝ (v.v i))

private def logSecond (u : Hess) := Real.log (fromRealSecond u).det.re

variable {i : κ} {x : I → ℂ} (v : a.Potential)

private theorem metric_localSecond (hx : x ∈ (a.e i).source) :
    v.metric i x = fromRealSecond (v.localSecond i x) :=
  gram_eq_fromRealSecond (((v.smooth i).contDiffAt
    ((a.e i).open_source.mem_nhds hx)).of_le (by norm_num))

private theorem localSecond_regular (hx : x ∈ (a.e i).source) :
    ContDiffAt ℝ 2 (v.localSecond i) x :=
  (((v.smooth i).contDiffAt ((a.e i).open_source.mem_nhds hx)).fderiv_right
    (m := 3) (by norm_num)).fderiv_right (by norm_num)

private theorem logSecond_regular (hx : x ∈ (a.e i).source) :
    ContDiffAt ℝ 2 logSecond (v.localSecond i x) := by
  have det := contDiffAt_det (fromRealSecond.contDiff.contDiffAt
    (x := v.localSecond i x) (n := 2))
  have pos : 0 < (fromRealSecond (v.localSecond i x)).det.re := by
    rw [← v.metric_localSecond hx]
    exact (Complex.pos_iff.mp (v.metric_det_pos hx)).1
  exact (Complex.reCLM.contDiff.contDiffAt.comp _ det).log pos.ne'

private theorem ricci_localSecond (hx : x ∈ (a.e i).source) :
    v.chartRicci i x =
      -fromRealSecond (fderiv ℝ (fderiv ℝ (logSecond ∘ v.localSecond i)) x) := by
  have eq : logDet (v.metric i) =ᶠ[𝓝 x] PotentialChart.complexify
      (logSecond ∘ v.localSecond i) := by
    filter_upwards [(a.e i).open_source.mem_nhds hx] with z hz
    rw [v.logDet_real hz, v.metric_localSecond hz]
    rfl
  rw [chartRicci, gram_congr _ _ eq,
    gram_eq_fromRealSecond ((v.logSecond_regular hx).comp x (v.localSecond_regular hx))]

private theorem trace_continuous {g h : A → Matrix I I ℂ} {p : A}
    (cg : ContinuousAt g p) (ch : ContinuousAt h p) (unit : IsUnit (g p).det) :
    ContinuousAt (fun q => ((g q)⁻¹ * h q).trace.re) p := by
  have inv := contDiff_inv (g := id) (n := 1) contDiffAt_id unit
  exact continuousAt_trace_re ((inv.continuousAt.comp (f := g) cg).mul ch)

theorem scalar_chart_continuousAt (u : A → a.Potential) {i : κ} (b : A) {x : W}
    (hx : x ∈ (a.e i).source)
    (c₂ : ContinuousAt (fun p : A × W => (u p.1).localSecond i p.2) (b,x))
    (c₃ : ContinuousAt (fun p : A × W => fderiv ℝ ((u p.1).localSecond i) p.2) (b,x))
    (c₄ : ContinuousAt (fun p : A × W =>
      fderiv ℝ (fderiv ℝ ((u p.1).localSecond i)) p.2) (b,x)) :
    ContinuousAt (fun p : A × W => (((u p.1).metric i p.2)⁻¹ *
      (u p.1).chartRicci i p.2).trace.re) (b,x) := by
  let D := fun t => (u t).localSecond i
  have near : ∀ᶠ p : A × W in 𝓝 (b,x), p.2 ∈ (a.e i).source :=
    continuousAt_snd.eventually ((a.e i).open_source.eventually_mem hx)
  have c := second_postcomp (f := D) (L := logSecond) c₂ c₃ c₄
    (near.mono fun p h => (u p.1).localSecond_regular h) ((u b).logSecond_regular hx)
  have cm : ContinuousAt (fun p : A × W => (u p.1).metric i p.2) (b,x) :=
    (fromRealSecond.continuous.continuousAt.comp c₂).congr
      (near.mono fun p hp => ((u p.1).metric_localSecond hp).symm)
  have cr : ContinuousAt (fun p : A × W => (u p.1).chartRicci i p.2) (b,x) :=
    (fromRealSecond.continuous.continuousAt.comp c).neg.congr
      (near.mono fun p hp => ((u p.1).ricci_localSecond hp).symm)
  exact trace_continuous cm cr (isUnit_iff_ne_zero.mpr ((u b).metric_det_pos hx).ne')

end Kahler.ComplexCover.Potential

namespace Kahler.ComplexCover.UnitAtlas
open Set Metric Filter Spatial
open scoped Topology

variable {A I M κ : Type*} [TopologicalSpace A] [Fintype I] [DecidableEq I]
  [TopologicalSpace M] {a : ComplexCover I κ M} (atlas : a.UnitAtlas)
  {D : Set A} {u : A → a.Potential} {f : A → M → ℝ} {b : a.Potential}
local notation "W" => (I → ℂ)

include atlas

/-- Adding back the fixed background only increases each derivative bound
by the norm of its local potentials on the same unit balls. -/
theorem total_family [Finite κ] (hb : b.Smooth) (rep : ∀ p, b.Represents (u p) (f p))
    (fam : ∀ i, BallFamily D (fun p => a.localScalar (f p) i)) (i : κ) :
    BallFamily D (fun p => (u p).v i) := by
  let F := fun p => a.localScalar (f p) i
  have h : BallFamily D F := fam i
  have eq (p : A) (y : W) (hy : y ∈ ball (0 : W) 1) :
      (u p).v i y = (F p + b.v i) y :=
    sub_eq_iff_eq_add.mp (rep p i y (atlas.inside i (ball_subset_closedBall hy)))
  have base := atlas.potential hb
  refine ⟨h.dense,fun y hy => ?_,fun p hp => ?_,fun j => ?_⟩
  · exact ((h.point y hy).add continuous_const).congr fun p => (eq p y hy).symm
  · exact ((h.smooth p hp).add ((hb i).mono
      (ball_subset_closedBall.trans (atlas.inside i)))).congr (eq p)
  · obtain ⟨C,cap⟩ := h.bound j
    refine ⟨C + ballNorm b.v j,fun p hp y hy => ?_⟩
    have germ : (u p).v i =ᶠ[𝓝 y] F p + b.v i :=
      (isOpen_ball.eventually_mem hy).mono (eq p)
    rw [(germ.iteratedFDeriv ℝ j).eq_of_nhds,
      iteratedFDeriv_add_apply (((h.smooth p hp).contDiffAt
        (isOpen_ball.mem_nhds hy)).of_le (by simp))
        ((base.at_ball i hy).of_le (by simp))]
    exact (norm_add_le _ _).trans (add_le_add (cap p hp y hy) (base.le i le_rfl hy))

/-- Any chartwise scalar representative is continuous in the parameter and
the base point. The inner balls cover the base. -/
theorem continuous_scalar (fam : ∀ i, BallFamily D (fun p => (u p).v i))
    {s : A → M → ℝ}
    (eq : ∀ p i y, y ∈ (a.e i).source →
      s p (a.e i y) = (((u p).metric i y)⁻¹ * (u p).chartRicci i y).trace.re) :
    Continuous (Function.uncurry s) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨p,x⟩
  obtain ⟨i,z,hz,rfl⟩ := atlas.cover x
  have src := atlas.inside i (ball_subset_closedBall hz)
  have tgt := (a.e i).map_source src
  have H := (fam i).deriv.deriv
  have ct := Potential.scalar_chart_continuousAt u p src (H.joint p hz)
    (H.deriv.joint p hz) (H.deriv.deriv.joint p hz)
  let inv (q : A × M) := (q.1, (a.e i).symm q.2)
  have ci : ContinuousAt inv (p,a.e i z) :=
    continuousAt_fst.prodMk (((a.e i).symm.continuousAt tgt).comp
      (f := Prod.snd) (x := (p,a.e i z)) continuousAt_snd)
  have e : inv (p,a.e i z) = (p,z) := Prod.ext rfl ((a.e i).left_inv src)
  rw [← e] at ct
  refine (ct.comp (f := inv) ci).congr ?_
  filter_upwards [continuousAt_snd.eventually ((a.e i).open_target.eventually_mem tgt)] with q hq
  have h := eq q.1 i _ ((a.e i).map_target hq)
  rw [(a.e i).right_inv hq] at h
  exact h.symm

end Kahler.ComplexCover.UnitAtlas
