module

public import Kahler.ChartBiLip
public import Kahler.LocalExtension
import Kahler.ConvexLevi
import Kahler.CoverShift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring

/-! # Local tests with prescribed trace and quadratic size

Subtract the affine Taylor polynomial of a local background potential,
then cut off in the ambient metric. On the inner ball the complex Hessian
is exactly the background form. Compactness fixes the size and radius
before the center or the metric used to take the trace is chosen.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Set Metric Filter ComplexHessian
open PotentialChart (complexify)
open scoped Topology

private theorem local_remainder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    ∃ U ∈ 𝓝 x, ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ U, ∀ z ∈ U,
      f z - f y - fderiv ℝ f y (z - y) ≤ C * dist z y ^ 2 := by
  obtain ⟨K, V, hv, lip⟩ := (hf.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hv (hf.eventually (by simp) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y))
  refine ⟨ball x r, ball_mem_nhds x hr, K, K.coe_nonneg, fun y hy z hz => ?_⟩
  let S := ball x r ∩ closedBall y (dist z y)
  have diff (p) (hp : p ∈ S) : DifferentiableAt ℝ f p :=
    (show ContDiffAt ℝ 2 f p from (sub hp.1).2).differentiableAt (by norm_num)
  have bound (p) (hp : p ∈ S) : ‖fderiv ℝ f p - fderiv ℝ f y‖ ≤ K * dist z y := by
    rw [← dist_eq_norm]
    exact (lip.dist_le_mul _ (sub hp.1).1 _ (sub hy).1).trans
      (mul_le_mul_of_nonneg_left hp.2 K.coe_nonneg)
  have cv := (convex_ball x r).inter (convex_closedBall y (dist z y))
  have rem := cv.norm_image_sub_le_of_norm_fderiv_le' diff bound
    ⟨hy, mem_closedBall_self dist_nonneg⟩ ⟨hz, mem_closedBall.mpr le_rfl⟩
  rw [Real.norm_eq_abs, ← dist_eq_norm, mul_assoc, ← sq] at rem
  exact (le_abs_self _).trans rem

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  {a : ComplexCover ι κ X} {b : a.Potential}

private theorem trace_of_germ {i : κ} {z : X} (hz : z ∈ (a.e i).target)
    (L : (ι → ℂ) →L[ℝ] ℝ) (c : ℝ) {u : X → ℝ}
    (eq : u =ᶠ[𝓝 z] (fun w => (b.v i w - L w) - c) ∘ (a.e i).symm)
    (g : a.Potential) :
    g.laplacian u z = Wedge.trace (b.frame g z).w := by
  let e := a.e i
  let y := e.symm z
  have hy : y ∈ e.source := e.map_target hz
  have back : e y = z := e.right_inv hz
  have germ : u ∘ e =ᶠ[𝓝 y] fun w => (b.v i w - L w) - c := by
    have tend : Tendsto e (𝓝 y) (𝓝 z) := back ▸ (e.continuousAt hy).tendsto
    filter_upwards [eq.comp_tendsto tend, e.open_source.mem_nhds hy] with w h hw
    change u (e w) = b.v i (e.symm (e w)) - L (e.symm (e w)) - c at h
    rw [e.left_inv hw] at h
    exact h
  have dv : ContDiffAt ℝ 2 (b.v i) y :=
    ((b.smooth i).contDiffAt (e.open_source.mem_nhds hy)).of_le (by norm_num)
  have dl : ContDiffAt ℝ 2 L y := L.contDiff.contDiffAt
  have du : ContDiffAt ℝ 2 (u ∘ e) y :=
    ((dv.sub dl).sub contDiffAt_const).congr_of_eventuallyEq germ
  have he : complexify (u ∘ e) =ᶠ[𝓝 y] complexify (fun w => (b.v i w - L w) - c) :=
    germ.mono fun _ h => congrArg Complex.ofReal h
  have sub : complexify (fun w => b.v i w - L w) = complexify (b.v i) - complexify L :=
    funext fun _ => Complex.ofReal_sub _ _
  rw [← back, g.laplacian_chart_at hy du, ← b.frame_T_re, b.frame_T_chart g hy, chartLap,
    gram_congr _ _ he, gram_complexify_sub_const, sub,
    gram_sub _ _ (contDiff_ofReal dv) (contDiff_ofReal dl), gram_real_clm, sub_zero]
  rfl

private theorem BackgroundDistance.trace_patch (base : b.BackgroundDistance) (x : X) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ V, ∃ f : X → ℝ,
      a.TwiceOn V f ∧ f y = 0 ∧ ∀ z ∈ V, f z ≤ C * dist z y ^ 2 ∧
        ∀ u : X → ℝ, u =ᶠ[𝓝 z] f → ∀ g : a.Potential,
          g.laplacian u z = Wedge.trace (b.frame g z).w := by
  obtain ⟨i, hx⟩ := a.covers x
  let e := a.e i
  obtain ⟨K, U, hu, lip⟩ := base.chart_inverse i x hx
  have reg : ContDiffAt ℝ 2 (b.v i) (e.symm x) :=
    ((b.smooth i).contDiffAt (e.open_source.mem_nhds (e.map_target hx))).of_le (by norm_num)
  obtain ⟨W, hw, M, hm, cap⟩ := local_remainder reg
  obtain ⟨V, sub, op, mem⟩ := _root_.mem_nhds_iff.mp (inter_mem hu
    (inter_mem (e.open_target.mem_nhds hx) ((e.continuousAt_symm hx).preimage_mem_nhds hw)))
  refine ⟨V, op, mem, M * (K : ℝ)^2, by positivity, fun y hy => ?_⟩
  let L := fderiv ℝ (b.v i) (e.symm y)
  let c := b.v i (e.symm y) - L (e.symm y)
  let f := (fun w => b.v i w - L w - c) ∘ e.symm
  refine ⟨f, ?_, sub_self _, fun z hz => ⟨?_, fun u he => trace_of_germ (sub hz).2.1 L c he⟩⟩
  · intro j z hz
    have hit := (sub hz.2).2.1
    have tr : ContDiffAt ℝ 2 (a.tr j i) z :=
      ((a.transition j i z hz.1 hit).restrict_scalars ℝ).of_le (by norm_num)
    have v : ContDiffAt ℝ 2 (b.v i) (a.tr j i z) :=
      ((b.smooth i).contDiffAt (e.open_source.mem_nhds (a.tr_mem hit))).of_le (by norm_num)
    exact (((v.sub L.contDiff.contDiffAt).sub contDiffAt_const).comp z tr).contDiffWithinAt
  · have h := cap (e.symm y) (sub hy).2.2 (e.symm z) (sub hz).2.2
    have up := pow_le_pow_left₀ dist_nonneg (lip.dist_le_mul z (sub hz).1 y (sub hy).1) 2
    rw [mul_pow] at up
    refine le_trans ?_ ((h.trans (mul_le_mul_of_nonneg_left up hm)).trans_eq (mul_assoc _ _ _).symm)
    change b.v i (e.symm z) - L (e.symm z) - c ≤ b.v i (e.symm z) - b.v i (e.symm y) -
      L (e.symm z - e.symm y)
    rw [map_sub]
    unfold c
    exact le_of_eq (by ring)

/-- A global C² test of size at most B r² with exactly the prescribed
Laplacian on the inner ball. Neither the value of its Laplacian outside
the ball nor the radius of any moving chart enters the estimate. -/
theorem BackgroundDistance.local_trace_barrier [CompactSpace X] [Nonempty X]
    (base : b.BackgroundDistance) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧ ∀ x : X, ∀ r : ℝ, 0 < r → r ≤ δ →
      ∃ v : a.Test, v.val x = 0 ∧ (∀ y, v.val y ≤ B * r ^ 2) ∧
        ∀ (g : a.Potential) y, dist x y < r →
          g.laplacian v.val y = Wedge.trace (b.frame g y).w := by
  choose V op mem C hC patch using base.trace_patch
  obtain ⟨s, cover⟩ := isCompact_univ.elim_finite_subcover V op
    (fun x _ => mem_iUnion.mpr ⟨x, mem x⟩)
  have finite : univ ⊆ ⋃ i : s, V i.val := by rw [iUnion_subtype]; exact cover
  obtain ⟨δ, hd, fit⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun i : s => op i.val) finite
  obtain ⟨j, _⟩ := fit (Classical.arbitrary X) (mem_univ _)
  obtain ⟨k, _, maxC⟩ := s.exists_max_image C ⟨j.val, j.property⟩
  have pos : 0 < 4 * C k + 1 := by linarith only [hC k]
  refine ⟨δ/2, 4 * C k + 1, half_pos hd, pos, fun x r hr small => ?_⟩
  obtain ⟨i, hi⟩ := fit x (mem_univ _)
  have sub : ball x (2*r) ⊆ V i.val := (ball_subset_ball (by linarith only [small] : 2*r ≤ δ)).trans hi
  obtain ⟨f, reg, center, control⟩ := patch i.val x (hi (mem_ball_self hd))
  obtain ⟨χ, bounds, supp, one⟩ := a.local_cutoff (isOpen_ball (x := x) (ε := 2*r))
    (isClosed_closedBall (x := x) (ε := r)) (closedBall_subset_ball (by linarith only [hr]))
  obtain ⟨F, smooth, eq⟩ := a.local_extension (op i.val) (isClosed_tsupport χ.val)
    (supp.trans sub) reg
  let v : a.Test := ⟨fun y => χ.val y * F y, fun l => ((χ.property l).of_le (by norm_num)).mul (smooth l)⟩
  have germ (y) (hy : dist x y < r) : v.val =ᶠ[𝓝 y] f := by
    have on := one y (mem_closedBall.mpr (by rw [dist_comm]; exact hy.le))
    have hs : y ∈ tsupport χ.val := subset_tsupport _ (show χ.val y ≠ 0 by
      rw [on.eq_of_nhds]; exact one_ne_zero)
    filter_upwards [on, eq y hs] with z hz he
    exact (congrArg₂ (· * ·) (show χ.val z = 1 from hz) he).trans (one_mul _)
  refine ⟨v, (germ x (by simpa using hr)).eq_of_nhds.trans center, fun y => ?_,
    fun g y hy => ?_⟩
  · have nn := mul_nonneg pos.le (sq_nonneg r)
    by_cases hy : y ∈ tsupport χ.val
    · have dy : dist y x ≤ 2*r := (mem_ball.mp (supp hy)).le
      have up := (control y (sub (supp hy))).1.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ dist_nonneg dy 2) (hC i.val))
      have scale : C i.val * (2*r)^2 ≤ (4*C k + 1) * r^2 := by
        rw [mul_pow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith only [maxC _ i.property]) (sq_nonneg _)
      change χ.val y * F y ≤ _
      rw [(eq y hy).eq_of_nhds]
      exact (mul_le_mul_of_nonneg_left (up.trans scale) (bounds y).1).trans
        (mul_le_of_le_one_left nn (bounds y).2)
    · change χ.val y * F y ≤ _
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
      exact nn
  · have loc : y ∈ ball x (2*r) := mem_ball.mpr (by rw [dist_comm]; linarith only [hy,hr])
    exact (control y (sub loc)).2 _ (germ y hy) g

end Kahler.ComplexCover.Potential
