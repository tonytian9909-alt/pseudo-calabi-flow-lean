module

public import Kahler.HolderSpaces.JetCoercivity
public import Kahler.RechartBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Choose

/-! # From unit-ball C³ control to the strong little Hölder norm

A partition piece need not lie in its own unit ball or be convex.
On a compact enlargement use compatible charts to read the C³ bound.
Only short segments from the original piece are used to estimate the
local increments in the strong norm.
-/
@[expose] public section
namespace Kahler.ComplexCover
open Metric Set Spatial Filter
open scoped ContDiff Topology

variable {I κ X : Type*} [Fintype I] [Fintype κ] [MetricSpace X]
  {a : ComplexCover I κ X} (w : a.UnitAtlas)

include w in
theorem UnitAtlas.hessian_increment (i : κ) {K : Set (I → ℂ)} (hk : IsCompact K)
    (sub : K ⊆ (a.e i).source) :
    ∃ ρ C : ℝ, 0 < ρ ∧ ∀ {f : X → ℝ}, a.SmoothScalar f →
      ∀ x ∈ K, ∀ y, dist x y < ρ →
        ‖fderiv ℝ (fderiv ℝ (f ∘ a.e i)) x - fderiv ℝ (fderiv ℝ (f ∘ a.e i)) y‖ ≤
          C * ballNorm (a.localScalar f) 3 * dist x y := by
  have compat : a.Compatible a := by
    constructor <;> exact fun i j y hi hj => (a.transition i j y hi hj).differentiableAt (by simp)
  obtain ⟨ρ,hρ,fit⟩ := hk.exists_cthickening_subset_open (a.e i).open_source sub
  obtain ⟨D,_,cap⟩ := compat.scalar_bound w i hk.cthickening fit 3
  refine ⟨ρ, (Nat.factorial 3 : ℝ) * D ^ 3, hρ, fun {f} hf x hx y hxy => ?_⟩
  have near := closedBall_subset_cthickening hx ρ
  rw [dist_eq_norm]
  refine (convex_closedBall x ρ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := fderiv ℝ (fderiv ℝ (f ∘ a.e i))) ?_ ?_
    (mem_closedBall.mpr ((dist_comm _ _).trans_le hxy.le)) (mem_closedBall_self hρ.le)
  · intro z hz
    have h := (hf i).contDiffAt ((a.e i).open_source.mem_nhds (fit (near hz)))
    exact ((h.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)
  · intro z hz
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
    exact cap hf 3 le_rfl z (near hz)

variable [CompactSpace X] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : E →L[ℝ] F} {r : Little.Realization X F}

include w in
/-- Choose the comparison constant before the scalar field, including
when the chosen strong norm is only equivalent to the chart norm. -/
theorem Coordinates.norm_le_ballNorm (c : a.Coordinates ι r)
    (lip : ∀ i, ChartBiLip (a.e i)) (S : F →L[ℝ] C(X,ℝ))
    (ev : ∀ f x, S f x = r.ev x f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : E, ∀ {f : X → ℝ}, a.SmoothScalar f →
      (∀ x, r.ev x (ι v) = f x) → ‖v‖ ≤ C * ballNorm (a.localScalar f) 3 := by
  choose ρ A hr bound using fun i =>
    w.hessian_increment i (c.pieces.piece_compact i) (c.pieces.piece_subset i)
  have small : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < 1 ∧ ∀ i, δ < ρ i :=
    (show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and
      ((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds |>.and
        (eventually_all.mpr fun i => (eventually_lt_nhds (hr i)).filter_mono nhdsWithin_le_nhds))
  obtain ⟨δ,hd,h1,near⟩ := small.exists
  obtain ⟨M,hM⟩ := (finite_range A).bddAbove
  let B := max M 0
  have hb : 0 ≤ B := le_max_right _ _
  obtain ⟨L,hl,est⟩ := c.bound_of_hessian lip S ev hd
  refine ⟨L * (B + 1), mul_nonneg hl (add_nonneg hb zero_le_one), fun v {f} hf h => ?_⟩
  let N := ballNorm (a.localScalar f) 3
  have hn : 0 ≤ N := (w.scalar hf).nonneg _
  have sup : ‖S (ι v)‖ ≤ N := by
    refine (ContinuousMap.norm_le _ hn).mpr fun x => ?_
    rw [ev,h,Real.norm_eq_abs]
    exact w.point hf _ _
  rw [mul_assoc, add_mul, one_mul]
  refine (est v (B*N) (mul_nonneg hb hn) ?_).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl sup) hl)
  intro i x y close
  have eq : (fun z => r.ev (a.e i z) (ι v)) = f ∘ a.e i := funext fun _ => h _
  rw [eq, mul_comm (dist x y ^ r.β)]
  have inc := bound i hf _ x.property _ (close.trans (near i))
  refine inc.trans (mul_le_mul (mul_le_mul_of_nonneg_right ?_ hn)
    (Real.self_le_rpow_of_le_one dist_nonneg (close.trans h1).le r.lt.le)
    dist_nonneg (mul_nonneg hb hn))
  exact (hM (mem_range_self i)).trans (le_max_left _ _)

end Kahler.ComplexCover
