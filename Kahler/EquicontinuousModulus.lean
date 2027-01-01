module

public import Kahler.Modulus
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! # A common modulus from spatial equicontinuity

The oscillation bound makes the supremum finite even across disconnected
components. No uniform bound on the additive constants is required.
-/
@[expose] public section
namespace Kahler
open Set

variable {T X : Type*} [MetricSpace X] [CompactSpace X] {S : Set T} {P : T → X → ℝ}

/-- The modulus works for every slice itself. The extra zero in the
supremum allows an empty family and handles negative radii. -/
theorem CommonModulus.of_equicontinuous {B : ℝ}
    (h : Equicontinuous (fun t : S => P t.val))
    (osc : ∀ t ∈ S, ∀ x y, |P t x - P t y| ≤ B) : CommonModulus P S := by
  let A (r : ℝ) : Set ℝ :=
    insert 0 {d | ∃ t ∈ S, ∃ x y, dist x y ≤ r ∧ d = |P t x - P t y|}
  have ne (r) : (A r).Nonempty := ⟨0, Or.inl rfl⟩
  have ub (r) : BddAbove (A r) := by
    refine ⟨max 0 B, ?_⟩
    rintro _ (rfl | ⟨t, ht, x, y, _, rfl⟩)
    · exact le_max_left _ _
    · exact (osc t ht x y).trans (le_max_right _ _)
  let w (r : ℝ) := sSup (A r)
  have hn (r) : 0 ≤ w r := le_csSup (ub r) (Or.inl rfl)
  have hz : w 0 = 0 := by
    refine le_antisymm (csSup_le (ne _) ?_) (hn _)
    rintro _ (rfl | ⟨t, _, x, y, hxy, rfl⟩)
    · exact le_rfl
    · simp [dist_eq_zero.mp (hxy.antisymm dist_nonneg)]
  refine ⟨w, ⟨?_, hz, ?_⟩, ?_⟩
  · refine Metric.continuousAt_iff.mpr fun ε he => ?_
    obtain ⟨δ, hd, hc⟩ := Metric.uniformEquicontinuous_iff.mp
      (CompactSpace.uniformEquicontinuous_of_equicontinuous h) (ε/2) (half_pos he)
    refine ⟨δ, hd, fun r hr => ?_⟩
    rw [Real.dist_eq, hz, sub_zero, abs_of_nonneg (hn r)]
    refine lt_of_le_of_lt (csSup_le (ne r) ?_) (half_lt_self he)
    rintro _ (rfl | ⟨t, ht, x, y, hxy, rfl⟩)
    · exact (half_pos he).le
    · rw [Real.dist_eq, sub_zero] at hr
      exact (Real.dist_eq _ _).symm.le.trans
        (hc x y (hxy.trans_lt ((le_abs_self _).trans_lt hr)) ⟨t,ht⟩).le
  · intro r _ s _ hrs
    apply csSup_le_csSup (ub s) (ne r)
    rintro _ (rfl | ⟨t, ht, x, y, hxy, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨t, ht, x, y, hxy.trans hrs, rfl⟩
  · intro δ hd t ht
    exact ⟨P t, h.continuous ⟨t, ht⟩, fun x y =>
      le_csSup (ub _) (Or.inr ⟨t, ht, x, y, le_rfl, rfl⟩), fun x => by simpa using hd⟩

/-- Joint continuity up to the end of a compact time interval suffices.
Only spatial distances are used to obtain the modulus. -/
theorem equicontinuous_of_compact {J : Type*} [MetricSpace J] {I : Set J}
    (hc : IsCompact I) {P : J → X → ℝ}
    (h : ContinuousOn (Function.uncurry P) (I ×ˢ univ)) :
    Equicontinuous (fun t : I => P t.val) := by
  apply UniformEquicontinuous.equicontinuous
  refine Metric.uniformEquicontinuous_iff.mpr fun ε he => ?_
  obtain ⟨δ, hd, hu⟩ := Metric.uniformContinuousOn_iff.mp
    ((hc.prod isCompact_univ).uniformContinuousOn_of_continuous h) ε he
  exact ⟨δ, hd, fun x y hxy t => hu (t.val,x) ⟨t.property, mem_univ _⟩
    (t.val,y) ⟨t.property, mem_univ _⟩ (by simpa [Prod.dist_eq, hd] using hxy)⟩

end Kahler
