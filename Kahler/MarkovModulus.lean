module

public import Kahler.ContinuousModulus
public import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Tactic.FieldSimp

/-! # Approximation by Markov operators via the second moment

For fixed x, apply positivity on both sides of the oscillation estimate
centered at x. Only the action on constants and squared distances enters
the resulting bound.
-/

@[expose] public section
namespace Kahler

variable {X : Type*} [MetricSpace X]

noncomputable def squaredDistance (x : X) : C(X, ℝ) :=
  ⟨fun y => dist x y ^ 2, (continuous_const.dist continuous_id).pow 2⟩

@[simp] theorem squaredDistance_apply (x y : X) :
    squaredDistance x y = dist x y ^ 2 := rfl

/-- Tian–Zheng, p. 47. An upper bound for the second moment of the
operator at x controls its approximation error at that same point. -/
theorem modulus_of_second_moment [CompactSpace X] (S : C(X, ℝ) →L[ℝ] C(X, ℝ))
    (mono : Monotone S) (fixed : ∀ c, S (ContinuousMap.const X c) = ContinuousMap.const X c)
    (v : C(X, ℝ)) {r : ℝ} (hr : 0 < r)
    (osc : ∀ x y, |v x - v y| ≤ 2 * (1 + dist x y ^ 2 / r ^ 2) * continuousModulus v r)
    (x : X) :
    |S v x - v x| ≤ 2 * (1 + S (squaredDistance x) x / r ^ 2) * continuousModulus v r := by
  let M := continuousModulus v r
  let A := ContinuousMap.const X (2 * M) + (2 * M / r ^ 2) • squaredDistance x
  have affine (d : ℝ) : 2 * (1 + d / r ^ 2) * M = 2 * M + (2 * M / r ^ 2) * d := by
    field_simp
  have bound (y) : |(v - ContinuousMap.const X (v x)) y| ≤ A y := by
    change |v y - v x| ≤ 2 * M + (2 * M / r ^ 2) * dist x y ^ 2
    rw [← affine, abs_sub_comm]
    exact osc x y
  have lo : -A ≤ v - ContinuousMap.const X (v x) := fun y => (abs_le.mp (bound y)).1
  have hi : v - ContinuousMap.const X (v x) ≤ A := fun y => (abs_le.mp (bound y)).2
  have cap : |S v x - v x| ≤ S A x := by
    have left := mono lo
    have right := mono hi
    rw [map_neg, map_sub, fixed] at left
    rw [map_sub, fixed] at right
    exact abs_le.mpr ⟨left x, right x⟩
  refine cap.trans_eq ?_
  rw [affine]
  unfold A
  rw [map_add, fixed, map_smul]
  rfl

end Kahler
