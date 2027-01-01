module

public import Kahler.Modulus
public import Mathlib.Topology.ContinuousMap.Compact

/-! # The least oscillation bound on pairs at a given distance

Inserting zero handles negative radii and the empty domain. On compact
spaces the supremum is finite and tends to zero at zero. At positive
radii a jump is possible, for example on a two-point space.
-/
@[expose] public section
namespace Kahler

variable {X : Type*} [PseudoMetricSpace X] (v : C(X, ℝ))

/-- The least nonnegative bound on increments of v at distance at most r. -/
noncomputable def continuousModulus (r : ℝ) : ℝ :=
  sSup (insert 0 {z | ∃ x y, dist x y ≤ r ∧ z = |v x - v y|})

theorem continuousModulus_le {r M : ℝ} (hn : 0 ≤ M)
    (h : ∀ x y, dist x y ≤ r → |v x - v y| ≤ M) : continuousModulus v r ≤ M := by
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro _ (rfl | ⟨x, y, hxy, rfl⟩)
  · exact hn
  · exact h x y hxy

variable [CompactSpace X]

private theorem modulus_bddAbove (r : ℝ) :
    BddAbove (insert 0 {z | ∃ x y, dist x y ≤ r ∧ z = |v x - v y|}) := by
  refine ⟨‖v‖ + ‖v‖, ?_⟩
  rintro _ (rfl | ⟨x, y, _, rfl⟩)
  · exact add_nonneg (norm_nonneg _) (norm_nonneg _)
  · rw [← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans (add_le_add (v.norm_coe_le_norm x) (v.norm_coe_le_norm y))

theorem continuousModulus_nonneg (r : ℝ) : 0 ≤ continuousModulus v r :=
  le_csSup (modulus_bddAbove v r) (Or.inl rfl)

theorem le_continuousModulus {x y : X} {r : ℝ} (h : dist x y ≤ r) :
    |v x - v y| ≤ continuousModulus v r :=
  le_csSup (modulus_bddAbove v r) (Or.inr ⟨x, y, h, rfl⟩)

theorem continuousModulus_le_iff {r M : ℝ} :
    continuousModulus v r ≤ M ↔ 0 ≤ M ∧ ∀ x y, dist x y ≤ r → |v x - v y| ≤ M :=
  ⟨fun h => ⟨(continuousModulus_nonneg v r).trans h,
    fun _ _ hxy => (le_continuousModulus v hxy).trans h⟩,
    fun h => continuousModulus_le v h.1 h.2⟩

theorem continuousModulus_monotone : Monotone (continuousModulus v) :=
  fun _ _ hrs => continuousModulus_le v (continuousModulus_nonneg v _)
    fun _ _ h => le_continuousModulus v (h.trans hrs)

@[simp] theorem continuousModulus_zero : continuousModulus v 0 = 0 := by
  refine le_antisymm (continuousModulus_le v le_rfl ?_) (continuousModulus_nonneg v 0)
  intro x y h
  have same := Metric.inseparable_iff.mpr (h.antisymm dist_nonneg)
  simp [(same.map v.continuous).eq]

theorem continuousModulus_of_nonpos {r : ℝ} (hr : r ≤ 0) : continuousModulus v r = 0 :=
  le_antisymm ((continuousModulus_monotone v hr).trans_eq (continuousModulus_zero v))
    (continuousModulus_nonneg v r)

theorem continuousModulus_continuousAt : ContinuousAt (continuousModulus v) 0 := by
  refine Metric.continuousAt_iff.mpr fun ε he => ?_
  obtain ⟨δ, hd, hu⟩ := v.uniform_continuity (ε / 2) (half_pos he)
  refine ⟨δ, hd, fun r hr => ?_⟩
  rw [Real.dist_eq, continuousModulus_zero, sub_zero, abs_of_nonneg (continuousModulus_nonneg v r)]
  rw [Real.dist_eq, sub_zero] at hr
  refine (continuousModulus_le v (half_pos he).le ?_).trans_lt (half_lt_self he)
  intro x y hxy
  rw [← Real.dist_eq]
  exact (hu (hxy.trans_lt ((le_abs_self _).trans_lt hr))).le

theorem continuousModulus_modulus : Modulus (continuousModulus v) :=
  ⟨continuousModulus_continuousAt v, continuousModulus_zero v,
    (continuousModulus_monotone v).monotoneOn _⟩

end Kahler
