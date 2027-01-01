module

public import Kahler.Hyperconvex
public import Kahler.MixedGradient
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Kahler.Dbar.FlatDbar
import Mathlib.Tactic.NormNum

/-! # Smooth quadratic domains enclosing coordinate polydiscs

The level parameter is a squared Euclidean radius. Coordinate polydiscs
are balls for the sup norm and require a factor of the complex dimension.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MixedGradient Set Metric
open scoped ContDiff ComplexOrder

variable {m : ℕ} {R r : ℝ}
local notation "W" => (Fin m → ℂ)

/-- The open Euclidean ball of squared radius `R` in sup-norm coordinates. -/
def quadraticDomain (q : W) (R : ℝ) : Set W := {x | mass (x - q) < R}

theorem quadraticDomain_eq_image (q : W) (R : ℝ) :
    quadraticDomain q R = (EuclideanSpace.equiv (Fin m) ℂ).toHomeomorph ''
      ball (WithLp.toLp 2 q) (Real.sqrt R) := by
  rw [Homeomorph.image_eq_preimage_symm]
  ext x
  change mass (x - q) < R ↔ dist (WithLp.toLp 2 x) (WithLp.toLp 2 q) < Real.sqrt R
  rw [Real.lt_sqrt dist_nonneg, EuclideanSpace.dist_sq_eq]
  simp only [mass, Pi.sub_apply, dist_eq_norm]

theorem quadraticDomain_bounded (q : W) (R : ℝ) :
    Bornology.IsBounded (quadraticDomain q R) := by
  rw [quadraticDomain_eq_image]
  exact ((isCompact_closedBall _ _).image
    (EuclideanSpace.equiv (Fin m) ℂ).toHomeomorph.continuous).isBounded.subset
    (image_mono ball_subset_closedBall)

/-- The same translated quadratic gives a smooth PSH exhaustion at every level.
Sublevels strictly below zero are closed in the ambient coordinate space. -/
theorem quadraticDomain_exhaustion (q : W) (R : ℝ) :
    ContDiff ℝ ∞ (fun x => mass (x - q) - R) ∧
    ContinuousPSHOn (quadraticDomain q R) (fun x => mass (x - q) - R) ∧
    (∀ x ∈ quadraticDomain q R, mass (x - q) - R < 0) ∧
    ∀ c : ℝ, c < 0 → IsCompact {x | x ∈ quadraticDomain q R ∧ mass (x - q) - R ≤ c} := by
  have sm : ContDiff ℝ ∞ (fun x => mass (x - q)) :=
    mass_smooth.comp (contDiff_id.sub contDiff_const)
  have p : ContinuousPSHOn univ (fun x => mass (x - q)) := by
    rw [continuousPSHOn_iff_gram isOpen_univ (sm.of_le (by simp)).contDiffOn]
    intro x _
    have eq := gram_centered_mass 1 q x
    simp only [one_mul, one_smul] at eq
    rw [eq]
    exact Matrix.PosSemidef.one
  refine ⟨sm.sub contDiff_const, (p.mono (subset_univ _)).sub_const R,
    fun _ hx => sub_neg.mpr hx, fun c hc => ?_⟩
  have eq : {x | x ∈ quadraticDomain q R ∧ mass (x - q) - R ≤ c} =
      {x | mass (x - q) - R ≤ c} := by
    ext x
    exact and_iff_right_of_imp fun h => sub_neg.mp (lt_of_le_of_lt h hc)
  exact (isCompact_iff_isClosed_bounded.mpr
    ⟨eq.symm ▸ isClosed_le (sm.continuous.sub continuous_const) continuous_const,
      (quadraticDomain_bounded q R).subset fun _ hx => hx.1⟩)

theorem hyperconvex_quadraticDomain (q : W) (hR : 0 < R) :
    Hyperconvex (quadraticDomain q R) := by
  refine ⟨?_, ?_, quadraticDomain_bounded q R, _, (quadraticDomain_exhaustion q R).2⟩
  · rw [quadraticDomain_eq_image]
    exact (EuclideanSpace.equiv (Fin m) ℂ).toHomeomorph.isOpenMap _ isOpen_ball
  · rw [quadraticDomain_eq_image]
    exact ((convex_ball _ _).isConnected ⟨_, mem_ball_self (Real.sqrt_pos.mpr hR)⟩).image _
      (EuclideanSpace.equiv (Fin m) ℂ).toHomeomorph.continuous.continuousOn

theorem closedBall_subset_quadraticDomain_of_lt (q : W) (h : (m : ℝ) * r^2 < R) :
    closedBall q r ⊆ quadraticDomain q R := by
  intro x hx
  refine (mass_le (x - q)).trans_lt (lt_of_le_of_lt ?_ h)
  rw [Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_iff_norm.mp hx) 2) (Nat.cast_nonneg _)

/-- The radius-three closed polydisc lies strictly inside the quadratic domain
used for logarithmic tests at level `16m`. -/
theorem closedBall_subset_quadraticDomain (hm : 0 < m) (q : W) :
    closedBall q 3 ⊆ quadraticDomain q ((m : ℝ) * 16) :=
  closedBall_subset_quadraticDomain_of_lt q
    (mul_lt_mul_of_pos_left (by norm_num) (Nat.cast_pos.mpr hm))

end Kahler
