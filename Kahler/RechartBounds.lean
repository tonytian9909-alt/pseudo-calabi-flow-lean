module

public import Kahler.BallRefinement
public import Kahler.RechartAut
import Kahler.HolomorphicSmooth
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Reading unit ball estimates on a compact part of any compatible chart

For each point we only need a single comparison chart whose unit ball
contains it. The transition may have unbounded derivatives on the
full chart overlap. Compactness supplies a bound after allowing the
choice of comparison chart to depend on the point.
-/
@[expose] public section
namespace Kahler
open Set Filter Metric
open scoped ContDiff Topology

namespace Spatial

/-- A local chain rule estimate with one coefficient for all orders
up to k. Only derivatives on the two open domains enter the estimate. -/
theorem comp_bound_on {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {s : Set E} {t : Set F} {f : E → F} {g : F → G} {x : E} {k j : ℕ} {D B : ℝ}
    (hs : IsOpen s) (ht : IsOpen t) (map : MapsTo f s t) (hx : x ∈ s)
    (hf : ContDiffOn ℝ k f s) (hg : ContDiffOn ℝ k g t)
    (hd : 1 ≤ D) (bound : ∀ n ≤ k, ‖iteratedFDeriv ℝ n f x‖ ≤ D)
    (cap : ∀ n ≤ k, ‖iteratedFDeriv ℝ n g (f x)‖ ≤ B) (hj : j ≤ k) :
    ‖iteratedFDeriv ℝ j (g ∘ f) x‖ ≤ k.factorial * D ^ k * B := by
  have hn : 0 ≤ B := (norm_nonneg _).trans (cap 0 (Nat.zero_le _))
  have hD : 0 ≤ D := zero_le_one.trans hd
  have h : ‖iteratedFDerivWithin ℝ j (g ∘ f) s x‖ ≤ j.factorial * B * D ^ j := by
    refine norm_iteratedFDerivWithin_comp_le hg hf (by exact_mod_cast hj)
      ht.uniqueDiffOn hs.uniqueDiffOn map hx ?_ ?_
    · intro n h
      rw [iteratedFDerivWithin_of_isOpen n ht (map hx)]
      exact cap n (h.trans hj)
    · intro n pos h
      rw [iteratedFDerivWithin_of_isOpen n hs hx]
      exact (bound n (h.trans hj)).trans (le_self_pow₀ hd (Nat.ne_of_gt pos))
  rw [iteratedFDerivWithin_of_isOpen j hs hx, mul_right_comm] at h
  apply h.trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le hj))
    (pow_le_pow_right₀ hd hj) (pow_nonneg hD j) (Nat.cast_nonneg _)) hn

end Spatial

namespace ComplexCover
open Spatial
variable {ι κ M J : Type*} [Fintype ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {c : ComplexCover ι J M}
local notation "W" => (ι → ℂ)

namespace Compatible
variable (h : a.Compatible c) (atlas : c.UnitAtlas) (i : κ) {K : Set (ι → ℂ)}
include h

theorem transition_smooth (l : J) :
    ContDiffOn ℝ ∞ ((c.e l).symm ∘ a.e i) ((a.e i).source ∩ a.e i ⁻¹' (c.e l).target) := by
  have op := (a.e i).isOpen_inter_preimage (c.e l).open_target
  exact (smooth_of_complex_differentiable op
    (fun _ z => (h.forward z.1 z.2).differentiableWithinAt)).restrict_scalars ℝ

include atlas

/-- The comparison charts and the bound are independent of the function
being differentiated. The bound controls the whole finite jet. -/
theorem transition_bound (compact : IsCompact K) (sub : K ⊆ (a.e i).source) (k : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ y ∈ K, ∃ l : J, a.e i y ∈ (c.e l).target ∧
      (c.e l).symm (a.e i y) ∈ ball 0 1 ∧
      ∀ n ≤ k, ‖iteratedFDeriv ℝ n ((c.e l).symm ∘ a.e i) y‖ ≤ D := by
  have all : ∀ᶠ p : ℝ × W in (atTop : Filter ℝ) ×ˢ 𝓝ˢ K,
      ∃ l : J, a.e i p.2 ∈ (c.e l).target ∧ (c.e l).symm (a.e i p.2) ∈ ball 0 1 ∧
        ∀ n ≤ k, ‖iteratedFDeriv ℝ n ((c.e l).symm ∘ a.e i) p.2‖ ≤ p.1 := by
    apply compact.mem_prod_nhdsSet_of_forall
    intro x hx
    obtain ⟨l,z,hz,e⟩ := atlas.cover (a.e i x)
    have src := atlas.inside l (ball_subset_closedBall hz)
    have tgt : a.e i x ∈ (c.e l).target := e ▸ (c.e l).map_source src
    let f := (c.e l).symm ∘ a.e i
    have inside : f x ∈ ball 0 1 := by
      rw [show f x = z from (congrArg (c.e l).symm e.symm).trans ((c.e l).left_inv src)]
      exact hz
    have smooth : ContDiffAt ℝ ∞ f x := (h.transition_smooth i l).contDiffAt
      (((a.e i).isOpen_inter_preimage (c.e l).open_target).mem_nhds ⟨sub hx,tgt⟩)
    have bounds : ∀ᶠ p : ℝ × W in (atTop : Filter ℝ) ×ˢ 𝓝 x,
        ∀ n : Fin (k+1), ‖iteratedFDeriv ℝ n.val f p.2‖ ≤ p.1 := by
      refine eventually_all.mpr fun n => ?_
      have ct : ContinuousAt (fun y => ‖iteratedFDeriv ℝ n.val f y‖) x :=
        (smooth.continuousAt_iteratedFDeriv (by simp)).norm
      obtain ⟨B,hB⟩ := exists_gt ‖iteratedFDeriv ℝ n.val f x‖
      filter_upwards [tendsto_snd.eventually (ct.eventually (gt_mem_nhds hB)),
        tendsto_fst.eventually (eventually_ge_atTop B)] with p hp hB'
      exact hp.le.trans hB'
    filter_upwards [bounds, tendsto_snd.eventually
      (((a.e i).continuousAt (sub hx)).eventually ((c.e l).open_target.eventually_mem tgt)),
      tendsto_snd.eventually (smooth.continuousAt.eventually (isOpen_ball.eventually_mem inside))]
      with p cap target mem
    exact ⟨l,target,mem,fun n hn => cap ⟨n,Nat.lt_succ_of_le hn⟩⟩
  obtain ⟨D,hd,cap⟩ := ((eventually_ge_atTop 1).and all.curry).exists
  exact ⟨D,hd,fun y hy => cap.self_of_nhdsSet y hy⟩

variable [Finite J]

/-- Restrict all orders up to k from a compatible unit atlas. The dependence
on the order is explicit once the transition bound D has been chosen. -/
theorem scalar_bound (compact : IsCompact K) (sub : K ⊆ (a.e i).source) (k : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {f : M → ℝ}, c.SmoothScalar f → ∀ j ≤ k, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ j (f ∘ a.e i) y‖ ≤ k.factorial * D ^ k * ballNorm (c.localScalar f) k := by
  obtain ⟨D,hd,charts⟩ := h.transition_bound atlas i compact sub k
  refine ⟨D,hd,fun {f} hf j hj y hy => ?_⟩
  obtain ⟨l,target,mem,bound⟩ := charts y hy
  have op := (a.e i).isOpen_inter_preimage (c.e l).open_target
  have germ : f ∘ a.e i =ᶠ[𝓝 y] (f ∘ c.e l) ∘ ((c.e l).symm ∘ a.e i) := by
    filter_upwards [op.eventually_mem ⟨sub hy,target⟩] with z hz
    exact congrArg f ((c.e l).right_inv hz.2).symm
  rw [(germ.iteratedFDeriv ℝ j).eq_of_nhds]
  exact comp_bound_on op (c.e l).open_source (fun _ z => (c.e l).map_target z.2)
    ⟨sub hy,target⟩ ((h.transition_smooth i l).of_le (by simp)) ((hf l).of_le (by simp))
    hd bound (fun n hn => (atlas.scalar hf).le l hn mem) hj

/-- Two finite compatible unit atlases admit a norm comparison at each
order. Use the symmetric compatibility for the opposite inequality. -/
theorem ballNorm_bound [Finite κ] (original : a.UnitAtlas) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {f : M → ℝ}, c.SmoothScalar f →
      ballNorm (a.localScalar f) k ≤ C * ballNorm (c.localScalar f) k := by
  choose D _ cap using fun i =>
    h.scalar_bound atlas i (isCompact_closedBall _ _) (original.inside i) k
  let cost (i : κ) : ℝ := k.factorial * D i ^ k
  obtain ⟨A,hA⟩ := (finite_range cost).bddAbove
  refine ⟨max 1 A, le_max_left _ _, fun {f} hf => ?_⟩
  have nonneg := (atlas.scalar hf).nonneg k
  refine ballNorm_le (mul_nonneg (zero_le_one.trans (le_max_left _ _)) nonneg)
    (fun i j hj y hy => ?_)
  exact (cap i hf j hj y (ball_subset_closedBall hy)).trans
    (mul_le_mul_of_nonneg_right ((hA (mem_range_self i)).trans (le_max_right _ _)) nonneg)

end Compatible

/-- The original cover may be infinite. The finite comparison family
is selected by compactness before choosing the scalar function. -/
theorem ballRefinement_bound [CompactSpace M] (a : ComplexCover ι κ M) (i : κ)
    {K : Set (ι → ℂ)} (compact : IsCompact K) (sub : K ⊆ (a.e i).source) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : M → ℝ}, a.SmoothScalar f → ∀ j ≤ k, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ j (f ∘ a.e i) y‖ ≤ C * ballNorm (a.ballRefinement.localScalar f) k := by
  obtain ⟨D,hd,cap⟩ := a.ballRechart.compatible.scalar_bound a.ballRefinement_unit i compact sub k
  exact ⟨_,mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans hd) _),
    fun {_} hf => cap hf.onBalls⟩

end ComplexCover
end Kahler
