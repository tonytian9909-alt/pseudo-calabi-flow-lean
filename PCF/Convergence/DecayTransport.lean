module

public import PCF.Stability.LocalStability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Moving the starting time or the coordinates of an exponential estimate

A positive-time tail is enough for rough initial data. Extending the rate all
the way back to zero requires separate bounds on the initial compact interval.
-/
@[expose] public section
namespace PCF.Flow.ParabolicTheory
open Set

variable {G H X : Type*} [Group G] [MulAction G H]
  {m : Model H X} {err : Errors H} {φ : ℝ → H} {l : H} {r s : ℝ}

/-- Restart an existing global solution at s. Cauchy translation is
only assumed on bounded half-open intervals. -/
theorem translate_global (c : ContinuationEstimates.Cauchy m.criterionEquation)
    (sol : m.Solution φ (Ici 0)) (hs : 0 ≤ s) :
    m.Solution (fun t => φ (t+s)) (Ici 0) := by
  apply c.locality
  intro t ht
  have sub : Ico s (t+1+s) ⊆ Ici 0 := fun _ h => hs.trans h.1
  have shift := c.translate φ s _ s (solution_restrict c sol sub)
  rw [sub_self, add_sub_cancel_right] at shift
  refine ⟨_, _, shift, ?_, fun _ _ => rfl⟩
  exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Iio (t+1), Iio_mem_nhds (lt_add_one t), fun _ h => ⟨h.2, h.1⟩⟩

theorem TailRate.unshift (rate : TailRate err (fun t => φ (t+s)) l r) :
    TailRate err φ l (s+r) := by
  obtain ⟨δ, hδ, bounds⟩ := rate
  refine ⟨δ, hδ, fun k => ?_⟩
  obtain ⟨C, hC, B⟩ := bounds k
  refine ⟨C, hC, fun t ht => ?_⟩
  have b := B (t-s) (by linarith)
  simpa only [sub_add_cancel, sub_sub] using b

/-- Only one fixed automorphism is inverted. The comparison constants
may depend on the automorphism and the order. -/
theorem TailRate.pullback (g : G)
    (fixed : ∀ k : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : H,
      err.total k (g⁻¹ • x) (g⁻¹ • y) ≤ K * err.total k x y)
    (rate : TailRate err (fun t => g • φ t) l s) :
    TailRate err φ (g⁻¹ • l) s := by
  obtain ⟨δ, hδ, bounds⟩ := rate
  refine ⟨δ, hδ, fun k => ?_⟩
  obtain ⟨C, hC, B⟩ := bounds k
  obtain ⟨K, hK, comp⟩ := fixed k
  refine ⟨K*C, mul_nonneg hK hC, fun t ht => ?_⟩
  have h := comp (g • φ t) l
  rw [inv_smul_smul] at h
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (B t ht) hK)

/-- Direct all-time version for an already bounded initial segment. -/
theorem TailRate.exponential (rate : TailRate err φ l s)
    (early : ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 s, err.total k (φ t) l ≤ B) :
    Exponential err φ l := by
  obtain ⟨δ, hd, late⟩ := rate
  refine ⟨δ, hd, fun k => ?_⟩
  obtain ⟨B, hb, first⟩ := early k
  obtain ⟨C, _, last⟩ := late k
  exact extend_rate hd hb (fun t ht hs => first _ ⟨ht, hs⟩) last

end PCF.Flow.ParabolicTheory
