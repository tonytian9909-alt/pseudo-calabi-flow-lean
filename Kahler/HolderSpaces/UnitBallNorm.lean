module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Choose

/-! # Uniform Cᵏ norms on a finite family of unit balls

Take one supremum over the charts and the orders through k. Values on
the open balls suffice. Regularity on their closures supplies finiteness.
The target can be a space of tensors.
-/
@[expose] public section
noncomputable section
namespace Kahler.Spatial
open Set Metric
open scoped ContDiff

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Ambient smoothness is tested also at the boundary. -/
def OnBalls (f : ι → E → F) : Prop :=
  ∀ i, ∀ x ∈ closedBall (0 : E) 1, ContDiffAt ℝ ∞ (f i) x

def ballDerivatives (f : ι → E → F) (k : ℕ) : Set ℝ :=
  insert 0 {r | ∃ i, ∃ j ≤ k, ∃ x ∈ ball (0 : E) 1, ‖iteratedFDeriv ℝ j (f i) x‖ = r}

/-- Maximum over all charts of the suprema of the operator norms of
the derivatives of orders 0 through k. Use with `OnBalls`. -/
def ballNorm (f : ι → E → F) (k : ℕ) : ℝ := sSup (ballDerivatives f k)

variable {f g : ι → E → F} {k j : ℕ} {B : ℝ}

theorem ballNorm_le (hb : 0 ≤ B)
    (h : ∀ i, ∀ j ≤ k, ∀ x ∈ ball (0 : E) 1, ‖iteratedFDeriv ℝ j (f i) x‖ ≤ B) :
    ballNorm f k ≤ B := by
  apply csSup_le ⟨0, Or.inl rfl⟩
  rintro r (rfl | ⟨i,j,hj,x,hx,rfl⟩)
  · exact hb
  · exact h i j hj x hx

namespace OnBalls

theorem sub (hf : OnBalls f) (hg : OnBalls g) : OnBalls (f - g) :=
  fun i x hx => (hf i x hx).sub (hg i x hx)

theorem at_ball (hf : OnBalls f) (i : ι) {x : E} (hx : x ∈ ball (0:E) 1) :
    ContDiffAt ℝ ∞ (f i) x := hf i x (ball_subset_closedBall hx)

variable [Finite ι] [FiniteDimensional ℝ E]

private theorem bounded (hf : OnBalls f) (k : ℕ) : BddAbove (ballDerivatives f k) := by
  have bd (p : ι × Fin (k+1)) : ∃ M : ℝ, ∀ x ∈ closedBall (0:E) 1,
      ‖iteratedFDeriv ℝ p.2.val (f p.1) x‖ ≤ M := by
    have c : ContinuousOn (fun x => ‖iteratedFDeriv ℝ p.2.val (f p.1) x‖)
        (closedBall (0:E) 1) := fun x hx =>
      ((hf p.1 x hx).continuousAt_iteratedFDeriv (by simp)).norm.continuousWithinAt
    obtain ⟨M,hM⟩ := (isCompact_closedBall _ _).bddAbove_image c
    exact ⟨M, fun x hx => hM (mem_image_of_mem _ hx)⟩
  choose M cap using bd
  obtain ⟨R,hR⟩ := (finite_range M).bddAbove
  refine ⟨max 0 R, ?_⟩
  rintro r (rfl | ⟨i,j,hj,x,hx,rfl⟩)
  · exact le_max_left _ _
  · let p : ι × Fin (k+1) := (i,⟨j,Nat.lt_succ_of_le hj⟩)
    exact (cap p x (ball_subset_closedBall hx)).trans
      ((hR (mem_range_self p)).trans (le_max_right _ _))

theorem nonneg (hf : OnBalls f) (k : ℕ) : 0 ≤ ballNorm f k :=
  le_csSup (hf.bounded k) (Or.inl rfl)

theorem le (hf : OnBalls f) (i : ι) (hj : j ≤ k) {x : E} (hx : x ∈ ball (0 : E) 1) :
    ‖iteratedFDeriv ℝ j (f i) x‖ ≤ ballNorm f k :=
  le_csSup (hf.bounded k) (Or.inr ⟨i,j,hj,x,hx,rfl⟩)

theorem point (hf : OnBalls f) (i : ι) (k : ℕ) {x : E} (hx : x ∈ ball (0 : E) 1) :
    ‖f i x‖ ≤ ballNorm f k := by
  simpa only [norm_iteratedFDeriv_zero] using hf.le i (Nat.zero_le k) hx

theorem mono (hf : OnBalls f) : Monotone (ballNorm f) :=
  fun _ l h => ballNorm_le (hf.nonneg l) (fun i _ hj _ hx => hf.le i (hj.trans h) hx)

theorem sub_le (hf : OnBalls f) (hg : OnBalls g) (k : ℕ) :
    ballNorm (f - g) k ≤ ballNorm f k + ballNorm g k := by
  refine ballNorm_le (add_nonneg (hf.nonneg k) (hg.nonneg k)) fun i j hj x hx => ?_
  rw [Pi.sub_apply, iteratedFDeriv_sub_apply ((hf.at_ball i hx).of_le (by simp))
    ((hg.at_ball i hx).of_le (by simp))]
  exact (norm_sub_le _ _).trans (add_le_add (hf.le i hj hx) (hg.le i hj hx))

/-- A bound for a fixed linear change of the target. -/
def LinearBound {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) (C : ℝ) : Prop := ∀ x, ‖L x‖ ≤ C * ‖x‖

/-- Uniform in the order and in the family of maps. -/
theorem linear_cost {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ B, 0 ≤ B → LinearBound L B → C ≤ B) ∧
      ∀ (f : ι → E → F) (g : ι → E → G), OnBalls f →
      (∀ i, ∀ x ∈ ball (0:E) 1, g i x = L (f i x)) →
      ∀ k, ballNorm g k ≤ C * ballNorm f k := by
  refine ⟨‖L‖, norm_nonneg _, (fun _ hb bound => L.opNorm_le_bound hb bound), fun u v smooth eq m => ?_⟩
  refine ballNorm_le (mul_nonneg (norm_nonneg _) (smooth.nonneg _)) fun i l hl x hx => ?_
  have h := smooth.at_ball i hx
  have germ : Filter.EventuallyEq (nhds x) (v i) (L ∘ u i) :=
    Filter.Eventually.mono (isOpen_ball.mem_nhds hx) (eq i)
  rw [(germ.iteratedFDeriv ℝ l).eq_of_nhds, L.iteratedFDeriv_comp_left h (by simp)]
  apply (L.norm_compContinuousMultilinearMap_le _).trans
  exact mul_le_mul_of_nonneg_left (smooth.le i hl hx) (norm_nonneg _)

theorem second_le (hf : OnBalls f) (m : ℕ) :
    ballNorm (fun i => fderiv ℝ (fderiv ℝ (f i))) m ≤ ballNorm f (m+2) := by
  refine ballNorm_le (hf.nonneg _) fun i l hl x hx => ?_
  rw [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
  exact hf.le i (Nat.add_le_add_right hl 2) hx

end OnBalls
end Kahler.Spatial
