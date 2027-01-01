module

public import Kahler.HolderSpaces.JetFamilyAt
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Maps.Proper.Basic

/-! # Spatial smoothness of a pointwise closure

A dense set of parameters supplies uniform bounds for every derivative on
the open unit ball. For each spatial point the quadratic Taylor estimate
defines a closed graph in a compact ball of linear maps. Its projection
covers every parameter, and uniqueness of the derivative makes this a
continuous family. Iteration takes place in the spatial variable alone.
-/
@[expose] public section
namespace Kahler
open Set Metric Filter
open scoped Topology ContDiff NNReal

variable {A W B : Type*} [TopologicalSpace A]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup B] [NormedSpace ℝ B]

structure BallFamily (D : Set A) (f : A → W → B) : Prop where
  dense : Dense D
  point : ∀ x ∈ ball (0 : W) 1, Continuous (fun a => f a x)
  smooth : ∀ a ∈ D, ContDiffOn ℝ ∞ (f a) (ball 0 1)
  bound : ∀ j : ℕ, ∃ C : ℝ, ∀ a ∈ D, ∀ x ∈ ball (0 : W) 1,
    ‖iteratedFDeriv ℝ j (f a) x‖ ≤ C

namespace BallFamily
variable {D : Set A} {f : A → W → B} {x : W}

private theorem remainder {g : W → B} {M : ℝ} (hm : 0 ≤ M)
    (smooth : ContDiffOn ℝ ∞ g (ball 0 1))
    (cap : ∀ z ∈ ball (0 : W) 1, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ M)
    (hx : x ∈ ball (0 : W) 1) {y : W} (hy : y ∈ ball (0 : W) 1) :
    ‖g y - g x - fderiv ℝ g x (y - x)‖ ≤ M * ‖y - x‖ * ‖y - x‖ := by
  have reg (z) (hz : z ∈ ball (0 : W) 1) := smooth.contDiffAt (isOpen_ball.mem_nhds hz)
  have d (z) (hz : z ∈ ball (0 : W) 1) : DifferentiableAt ℝ (fderiv ℝ g) z :=
    ((reg z hz).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have bd (z) (hz : z ∈ ball (0 : W) 1 ∩ closedBall x ‖y - x‖) :
      ‖fderiv ℝ g z - fderiv ℝ g x‖ ≤ M * ‖y - x‖ :=
    ((convex_ball (0 : W) 1).norm_image_sub_le_of_norm_fderiv_le d cap hx hz.1).trans
      (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact hz.2) hm)
  have cv := (convex_ball (0 : W) 1).inter (convex_closedBall x ‖y - x‖)
  have df (z) (hz : z ∈ ball (0 : W) 1 ∩ closedBall x ‖y - x‖) : DifferentiableAt ℝ g z :=
    (reg z hz.1).differentiableAt (by simp)
  exact cv.norm_image_sub_le_of_norm_fderiv_le' df bd
    ⟨hx, mem_closedBall_self (norm_nonneg _)⟩ ⟨hy, by rw [mem_closedBall, dist_eq_norm]⟩

private theorem hasDeriv_of_remainder {g : W → B} {M : ℝ} {L : W →L[ℝ] B}
    (hx : x ∈ ball (0 : W) 1)
    (rem : ∀ y ∈ ball (0 : W) 1, ‖g y - g x - L (y - x)‖ ≤ M * ‖y - x‖ * ‖y - x‖) :
    HasFDerivAt g L x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε he
  have cont : Continuous (fun y => M * ‖y - x‖) :=
    continuous_const.mul (continuous_id.sub continuous_const).norm
  filter_upwards [isOpen_ball.eventually_mem hx,
    cont.continuousAt.eventually (gt_mem_nhds (show M * ‖x - x‖ < ε by simpa using he))] with y hy small
  exact (rem y hy).trans (mul_le_mul_of_nonneg_right small.le (norm_nonneg _))

theorem map {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : BallFamily D f) (L : B →L[ℝ] V) : BallFamily D (fun a => L ∘ f a) := by
  refine ⟨h.dense, fun x hx => L.continuous.comp (h.point x hx),
    fun a ha => L.contDiff.comp_contDiffOn (h.smooth a ha), fun j => ?_⟩
  obtain ⟨C,bound⟩ := h.bound j
  refine ⟨‖L‖ * C,fun a ha y hy => ?_⟩
  rw [L.iteratedFDeriv_comp_left ((h.smooth a ha).contDiffAt (isOpen_ball.mem_nhds hy)) (by simp)]
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_left (bound a ha y hy) (norm_nonneg _))

theorem lipschitz (h : BallFamily D f) :
    ∃ M : ℝ≥0, ∀ a, LipschitzOnWith M (f a) (ball 0 1) := by
  obtain ⟨C,bd⟩ := h.bound 1
  refine ⟨C.toNNReal, fun a => LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_⟩
  refine closure_minimal ?_ (isClosed_le ((h.point y hy).dist (h.point z hz))
    (continuous_const (y := (C.toNNReal : ℝ) * dist y z))) (h.dense a)
  intro p hp
  change dist (f p y) (f p z) ≤ _
  rw [dist_eq_norm, dist_eq_norm]
  refine (convex_ball (0 : W) 1).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) ?_ ?_ hz hy
  · exact fun w hw => ((h.smooth p hp).contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt
      (by simp)
  · intro w hw
    rw [← norm_iteratedFDeriv_one]
    exact (bd p hp w hw).trans (Real.le_coe_toNNReal C)

theorem joint (h : BallFamily D f) (a : A) (hx : x ∈ ball (0 : W) 1) :
    ContinuousAt (fun p : A × W => f p.1 p.2) (a,x) := by
  obtain ⟨M,lip⟩ := h.lipschitz
  have cont : Continuous (fun p : A × W =>
      (M : ℝ) * dist p.2 x + dist (f p.1 x) (f a x)) :=
    (continuous_const.mul (continuous_snd.dist continuous_const)).add
      (((h.point x hx).comp continuous_fst).dist continuous_const)
  have lim := cont.tendsto (a,x)
  simp only [dist_self,mul_zero,add_zero] at lim
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ lim
  filter_upwards [continuousAt_snd.eventually (isOpen_ball.eventually_mem hx)] with p hp
  exact (dist_triangle _ (f p.1 x) _).trans
    (add_le_add ((lip p.1).dist_le_mul _ hp _ hx) le_rfl)

theorem family {β : ℝ} (h : BallFamily D f) (hb : 0 < β) (lt : β < 1)
    (a : A) (hx : x ∈ ball (0 : W) 1) : Little.FamilyAt β f a x := by
  obtain ⟨M,lip⟩ := h.lipschitz
  refine Little.FamilyAt.of_lip hb lt (h.joint a hx) ⟨M,?_⟩
  filter_upwards [continuousAt_snd.fst.eventually (isOpen_ball.eventually_mem hx),
    continuousAt_snd.snd.eventually (isOpen_ball.eventually_mem hx)] with p hy hz
  exact (lip p.1).dist_le_mul _ hy _ hz

variable [FiniteDimensional ℝ W] [FiniteDimensional ℝ B]

/-- A pointwise limit of the dense subfamily has a unique derivative.
At each fixed spatial point the derivative depends continuously on the parameter. -/
theorem derivative (h : BallFamily D f) (hx : x ∈ ball (0 : W) 1) :
    (∀ a, DifferentiableAt ℝ (f a) x) ∧ Continuous (fun a => fderiv ℝ (f a) x) := by
  obtain ⟨C,first⟩ := h.bound 1
  obtain ⟨M,second⟩ := h.bound 2
  let K := closedBall (0 : W →L[ℝ] B) C
  let : CompactSpace ↥K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let Γ := {p : A × ↥K | ∀ y ∈ ball (0 : W) 1,
    ‖f p.1 y - f p.1 x - p.2.val (y - x)‖ ≤ max M 0 * ‖y - x‖ * ‖y - x‖}
  have closed : IsClosed Γ := by
    unfold Γ
    simp only [ofPred_forall]
    refine isClosed_iInter fun y => isClosed_iInter fun hy => isClosed_le ?_ continuous_const
    exact ((((h.point y hy).sub (h.point x hx)).comp continuous_fst).sub
      ((continuous_subtypeVal.comp continuous_snd).clm_apply continuous_const)).norm
  have sub : D ⊆ Prod.fst '' Γ := by
    intro a ha
    have mem : fderiv ℝ (f a) x ∈ K := mem_closedBall_zero_iff.mpr
      (by simpa only [norm_iteratedFDeriv_one] using first a ha x hx)
    refine ⟨(a,⟨_,mem⟩), fun y hy => remainder (le_max_right M 0) (h.smooth a ha) ?_ hx hy,rfl⟩
    intro z hz
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact (second a ha z hz).trans (le_max_left _ _)
  have fiber (a : A) : ∃ L : K, (a,L) ∈ Γ := by
    obtain ⟨⟨b,L⟩,mem,rfl⟩ := closure_minimal sub (isClosedMap_fst_of_compactSpace _ closed)
      (h.dense a)
    exact ⟨L,mem⟩
  choose L hL using fiber
  have diff (a : A) : HasFDerivAt (f a) (L a).val x := hasDeriv_of_remainder hx (hL a)
  have cont : Continuous L := by
    apply continuous_of_isClosed_graph
    suffices e : Function.graph L = Γ by rw [e]; exact closed
    ext ⟨a,l⟩
    change L a = l ↔ (a,l) ∈ Γ
    exact ⟨fun e => e ▸ hL a, fun hl =>
      Subtype.ext ((diff a).unique (hasDeriv_of_remainder hx hl))⟩
  exact ⟨fun a => (diff a).differentiableAt,
    (continuous_subtypeVal.comp cont).congr fun a => (diff a).fderiv.symm⟩

theorem deriv (h : BallFamily D f) : BallFamily D (fun a => fderiv ℝ (f a)) := by
  refine ⟨h.dense, fun _ hx => (h.derivative hx).2, fun a ha y hy => ?_, fun j => ?_⟩
  · exact (((h.smooth a ha).contDiffAt (isOpen_ball.mem_nhds hy)).fderiv_right
      (by simp)).contDiffWithinAt
  · obtain ⟨C,bound⟩ := h.bound (j+1)
    refine ⟨C,fun a ha y hy => ?_⟩
    rw [norm_iteratedFDeriv_fderiv]
    exact bound a ha y hy

theorem regular (h : BallFamily D f) (a : A) : ContDiffOn ℝ ∞ (f a) (ball 0 1) := by
  refine contDiffOn_infty.mpr fun n => ?_
  induction n generalizing f with
  | zero => exact contDiffOn_zero.mpr fun _ hx =>
      ((h.derivative hx).1 a).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball, contDiffOn_clm_apply]
    exact ⟨fun _ hx => ((h.derivative hx).1 a).differentiableWithinAt, by simp,
      fun v => ih (h.deriv.map (ContinuousLinearMap.apply ℝ B v))⟩

theorem jet {β : ℝ} (h : BallFamily D f) (hb : 0 < β) (lt : β < 1)
    (a : A) (hx : x ∈ ball (0 : W) 1) : Little.JetFamilyAt β f a x := by
  refine ⟨?_,h.family hb lt a hx,h.deriv.family hb lt a hx,h.deriv.deriv.family hb lt a hx⟩
  filter_upwards [continuousAt_snd.eventually (isOpen_ball.eventually_mem hx)] with p hp
  exact ((h.regular p.1).contDiffAt (isOpen_ball.mem_nhds hp)).of_le (by simp)

end BallFamily
end Kahler
