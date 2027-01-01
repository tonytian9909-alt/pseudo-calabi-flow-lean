module

public import Kahler.JointStrong
public import Kahler.HolderSpaces.JetFamilyComp
public import Kahler.MetricBallNorm
public import Kahler.BallFamily
import Kahler.OrbitSmooth

/-! # From interior unit balls to the whole atlas

Choose an interior ball at each point. Its position in a second chart
need only be controlled locally. The parameter space is topological, so
all differentiations in a transition map are spatial.
-/
@[expose] public section
namespace Kahler
open Set Metric Filter Little Spatial
open scoped Topology ContDiff

variable {A : Type*} [TopologicalSpace A]

/-- The iterated derivative, in its multilinear representation, has the
same joint continuity on the ball as the original field. -/
theorem BallFamily.iterated {W B : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    {D : Set A} {f : A → W → B} (h : BallFamily D f) (k : ℕ) :
    BallFamily D (fun p => iteratedFDeriv ℝ k (f p)) := by
  suffices aux : BallFamily D (fun p => iteratedFDeriv ℝ k (f p)) ∧
      FiniteDimensional ℝ (W [×k]→L[ℝ] B) from aux.1
  induction k with
  | zero =>
    let e := continuousMultilinearCurryFin0 ℝ W B
    exact ⟨h.map e.symm.toContinuousLinearEquiv.toContinuousLinearMap,
      FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective⟩
  | succ k ih =>
    let := ih.2
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => W) B
    exact ⟨ih.1.deriv.map e.symm.toContinuousLinearEquiv.toContinuousLinearMap,
      FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective⟩

/-- Precompose with a fixed coordinate change without differentiating the parameter. -/
theorem Little.JetFamilyAt.comp_fixed {V W E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {β : ℝ} {p : A} {x : W}
    {f : A → V → E} {g : W → V} (h : JetFamilyAt β f p (g x))
    (hb : 0 < β) (lt : β < 1) (d : ContDiffAt ℝ 3 g x) :
    JetFamilyAt β (fun q => f q ∘ g) p x := by
  have j := JetFamilyAt.of_contDiffAt (f := fun _ : ℝ => g) hb lt
    (d.comp (f := Prod.snd) ((0 : ℝ),x) contDiffAt_snd)
  apply h.comp (g := fun _ => g) hb (j.reparam (g := fun _ : A => 0) continuousAt_const)
  obtain ⟨K,s,hs,lip⟩ := (d.of_le (m := 1) (by norm_num)).exists_lipschitzOnWith
  refine ⟨K,?_⟩
  filter_upwards [continuousAt_snd.fst.preimage_mem_nhds hs,
    continuousAt_snd.snd.preimage_mem_nhds hs] with q hx hy
  exact lip.dist_le_mul _ hx _ hy

namespace ComplexCover.UnitAtlas
variable {I κ X : Type*} [Fintype I] {f : A → X → ℝ} {D : Set A}
section Charts
variable [TopologicalSpace X]
  {a : ComplexCover I κ X} (atlas : a.UnitAtlas)
local notation "W" => (I → ℂ)
include atlas

theorem smooth_of_ball {v : X → ℝ}
    (h : ∀ i, ∀ z ∈ ball (0 : W) 1, ContDiffAt ℝ ∞ (v ∘ a.e i) z) :
    a.SmoothScalar v := by
  intro i z hz
  obtain ⟨j,y,hy,e⟩ := atlas.cover (a.e i z)
  exact (smoothAt_of_chart (atlas.inside j (ball_subset_closedBall hy))
    (h j y hy) i z hz e.symm).contDiffWithinAt

theorem jet_of_ball {β : ℝ} (hb : 0 < β) (lt : β < 1)
    (h : ∀ i p, ∀ z ∈ ball (0 : W) 1, JetFamilyAt β (fun q y => f q (a.e i y)) p z)
    (i : κ) (p : A) (z : W) (hz : z ∈ (a.e i).source) :
    JetFamilyAt β (fun q y => f q (a.e i y)) p z := by
  obtain ⟨j,y,hy,e⟩ := atlas.cover (a.e i z)
  have src := atlas.inside j (ball_subset_closedBall hy)
  have tgt : a.e i z ∈ (a.e j).target := e ▸ (a.e j).map_source src
  have mem : a.tr i j z ∈ ball 0 1 := by
    rwa [show a.tr i j z = y from (congrArg (a.e j).symm e.symm).trans ((a.e j).left_inv src)]
  apply ((h j p _ mem).comp_fixed hb lt ((tr_smooth hz tgt).of_le (by simp))).congr
  filter_upwards [continuousAt_snd.eventually (a.tr_local hz tgt)] with q hq
  exact congrArg (f q.1) hq.symm

/-- Uniform bounds at all orders are required only on the dense parameter set.
The pointwise continuities are those of the original scalar functions. -/
theorem ballfamily_of [Finite κ] (dense : Dense D)
    (val : ∀ x, Continuous (fun p => f p x))
    (reg : ∀ p ∈ D, a.SmoothScalar (f p))
    (bound : ∀ k, ∃ C : ℝ, ∀ p ∈ D, ballNorm (a.localScalar (f p)) k ≤ C)
    (i : κ) : BallFamily D (fun p => a.localScalar (f p) i) := by
  refine ⟨dense,fun z _ => val (a.e i z),fun p hp => ?_,fun k => ?_⟩
  · exact (reg p hp i).mono (ball_subset_closedBall.trans (atlas.inside i))
  · obtain ⟨C,cap⟩ := bound k
    exact ⟨C,fun p hp _ hz => ((atlas.scalar (reg p hp)).le i le_rfl hz).trans (cap p hp)⟩

variable (fam : ∀ i, BallFamily D (fun p => a.localScalar (f p) i))
include fam

theorem smooth_of_family (p : A) : a.SmoothScalar (f p) :=
  atlas.smooth_of_ball fun i _ hz =>
    ((fam i).regular p).contDiffAt (isOpen_ball.mem_nhds hz)

/-- The upper bound on the fixed balls passes to every parameter with the
same constant. No uniform control of chart transitions enters this step. -/
theorem ballNorm_of_family [Finite κ] {k : ℕ} {C : ℝ} (hc : 0 ≤ C)
    (bound : ∀ p ∈ D, ballNorm (a.localScalar (f p)) k ≤ C) (p : A) :
    ballNorm (a.localScalar (f p)) k ≤ C := by
  refine ballNorm_le hc fun i j hj z hz => ?_
  refine closure_minimal ?_ (isClosed_le (((fam i).iterated j).point z hz).norm
    (continuous_const (y := C))) ((fam i).dense p)
  exact fun q hq => ((atlas.scalar (atlas.smooth_of_family fam q)).le i hj hz).trans (bound q hq)

theorem jet_of_family {β : ℝ} (hb : 0 < β) (lt : β < 1)
    (i : κ) (p : A) (z : W) (hz : z ∈ (a.e i).source) :
    JetFamilyAt β (fun q y => f q (a.e i y)) p z :=
  atlas.jet_of_ball (f := f) hb lt (fun j q _ hy => (fam j).jet hb lt q hy) i p z hz

end Charts

variable [Fintype κ] [MetricSpace X] [CompactSpace X]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : E →L[ℝ] F} {r : Realization X F}
  {a : ComplexCover I κ X} (atlas : a.UnitAtlas)

include atlas in
/-- The same dense family lifts continuously to every compatible strong
coordinate space, with no differentiability assumption on its parameters. -/
theorem lift_family (fam : ∀ i, BallFamily D (fun p => a.localScalar (f p) i))
    (c : a.Coordinates ι r) (lip : ∀ i, ChartBiLip (a.e i)) :
    ∃ v : A → E, Continuous v ∧ ∀ p x, r.ev x (ι (v p)) = f p x :=
  c.lift_family lip (atlas.jet_of_family fam r.pos r.lt)

end ComplexCover.UnitAtlas
end Kahler
