module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-!
# Dissipation along the pseudo-Calabi flow

We write the energy identity of Tian–Zheng, arXiv:2612.44063v1, (6.5),
as E′ = −D. Here E is the Mabuchi energy along the flow and D is the
integral of the squared gradient of the velocity.
The late half-unit windows of Theorem 6.6 are contained in the intervals
of regularity (6.31). Only (6.5), continuity and a lower bound are needed
to find the times used in (6.32).
-/

public section

namespace PCF.Estimates

open Filter Set
open scoped Topology

/-- Nonnegative dissipation implies that the energy never increases. -/
theorem energy_antitone (E D : ℝ → ℝ) (hc : ContinuousOn E (Ici 0))
    (hd : ∀ t : ℝ, 0 < t → HasDerivAt E (-D t) t)
    (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ D t) :
    AntitoneOn E (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => -D t) (convex_Ici _) hc ?_ ?_
  · rw [interior_Ici]
    exact fun t ht => (hd t ht).hasDerivWithinAt
  · rw [interior_Ici]
    exact fun t ht => neg_nonpos.mpr (hn t (le_of_lt ht))

/-- A decreasing energy with a lower bound on nonnegative times has a finite limit. -/
theorem energy_has_limit (E : ℝ → ℝ) (hE : AntitoneOn E (Ici 0))
    (hl : ∃ b : ℝ, ∀ t : ℝ, 0 ≤ t → b ≤ E t) :
    ∃ L : ℝ, Tendsto E atTop (𝓝 L) := by
  obtain ⟨b, hb⟩ := hl
  let F : ℝ → ℝ := fun t => E (max 0 t)
  have hF : Antitone F :=
    fun _ _ h => hE (le_max_left _ _) (le_max_left _ _) (max_le_max le_rfl h)
  have hbelow : BddBelow (range F) := by
    refine ⟨b, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hb _ (le_max_left 0 t)
  refine ⟨_, (tendsto_atTop_ciInf hF hbelow).congr' ?_⟩
  exact (eventually_ge_atTop (0 : ℝ)).mono fun t ht => congrArg E (max_eq_right ht)

/-- Select a time in each late half-unit window at which dissipation tends to zero.
The mean value theorem identifies it with twice the energy drop on that window. -/
theorem dissipation_times (E D : ℝ → ℝ) (hc : ContinuousOn E (Ici 0))
    (hd : ∀ t : ℝ, 0 < t → HasDerivAt E (-D t) t)
    (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ D t)
    (hl : ∃ b : ℝ, ∀ t : ℝ, 0 ≤ t → b ≤ E t) :
    ∃ τ : ℕ → ℝ, (∀ j : ℕ, (j : ℝ) + 3 / 2 ≤ τ j ∧ τ j < (j : ℝ) + 2) ∧
      Tendsto (fun j => D (τ j)) atTop (𝓝 0) := by
  obtain ⟨L, hL⟩ := energy_has_limit E (energy_antitone E D hc hd hn) hl
  have hshift (c : ℝ) (hc' : 0 ≤ c) :
      Tendsto (fun j : ℕ => E ((j : ℝ) + c)) atTop (𝓝 L) := by
    have hle : ∀ j : ℕ, (j : ℝ) ≤ (j : ℝ) + c := fun _ => le_add_of_nonneg_right hc'
    exact hL.comp (tendsto_atTop_mono hle tendsto_natCast_atTop_atTop)
  have hstep (j : ℕ) : ∃ t : ℝ, ((j : ℝ) + 3 / 2 ≤ t ∧ t < (j : ℝ) + 2) ∧
      D t = 2 * (E ((j : ℝ) + 3 / 2) - E ((j : ℝ) + 2)) := by
    have ha : (0 : ℝ) ≤ (j : ℝ) + 3 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hab : (j : ℝ) + 3 / 2 < (j : ℝ) + 2 := by linarith
    obtain ⟨t, ht, ht'⟩ := exists_hasDerivAt_eq_slope E (fun s => -D s) hab
      (hc.mono fun _ h => ha.trans h.1) (fun s hs => hd s (ha.trans_lt hs.1))
    refine ⟨t, ⟨ht.1.le, ht.2⟩, ?_⟩
    have hs := (eq_div_iff (sub_pos.mpr hab).ne').mp ht'
    linarith
  choose τ hτ hD using hstep
  refine ⟨τ, hτ, ?_⟩
  simp_rw [hD]
  simpa using ((hshift (3 / 2) (by norm_num)).sub (hshift 2 (by norm_num))).const_mul (2 : ℝ)

end PCF.Estimates
