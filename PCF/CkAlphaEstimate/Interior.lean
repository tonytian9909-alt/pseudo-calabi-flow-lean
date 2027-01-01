module

public import PCF.Continuation.Criterion
public import PCF.Convergence.Limit
import Mathlib.Tactic.Linarith

/-! # Reuse the same Cheng–Tian estimates on every pulled-back window -/

@[expose] public section
namespace PCF.Flow
open Set

variable {H X : Type*} [PseudoMetricSpace X] {m : Model H X} {q : Observables H X}

/-- In (6.31), the first quarter-unit yields the moving Sobolev bound,
then the second gives all derivative bounds and metric comparability. -/
theorem Smoothing.of_analysis {a : ContinuationEstimates.Norms H m.n}
    (r : ContinuationEstimates.Analysis m.criterionEquation a)
    (same : q.gradF = a.grad a.p)
    (hi : ContinuationEstimates.Higher m.criterionEquation a q.size q.ellipticity) :
    Smoothing m q where
  gradient := by
    rintro ψ sol ⟨B, hb, hf⟩ ⟨w, hw, near⟩
    obtain ⟨δ, hp, h⟩ := r.toGradientEstimates.gradient B hb
    obtain ⟨D, hD⟩ := h w hw 1 (1/4) zero_lt_one (by norm_num)
    refine ⟨D, ?_⟩
    rintro _ ⟨j, t, ht, ht', rfl⟩
    have mem (u : ℝ) (hu : u ∈ Ico ((j : ℝ)+1) (j+1+1 : ℝ)) :
        ψ j u ∈ Model.late ψ 1 := ⟨j, u, hu.1, by linarith [hu.2], rfl⟩
    have sub : Ico ((j : ℝ)+1) (j+1+1 : ℝ) ⊆ Ici 0 :=
      fun _ hu => (add_nonneg (Nat.cast_nonneg j) zero_le_one).trans hu.1
    rw [same]
    exact hD (ψ j) _ (sol j) _ sub (fun u hu => hf _ (mem u hu))
      (fun u hu => near δ hp _ (mem u hu)) t ⟨by linarith, by linarith⟩
  bootstrap := by
    rintro ψ sol ⟨B, _, hf⟩ ⟨G, hg⟩
    obtain ⟨D, bounds⟩ := hi.bootstrap r B G (3/4) (1/4) (by norm_num) (by norm_num)
    have aux (k : ℕ) : ∃ K : ℝ, ∀ h ∈ Model.late ψ (3/2),
        q.size k h ≤ K ∧ q.ellipticity h ≤ D := by
      obtain ⟨K, hK⟩ := bounds k
      refine ⟨K, ?_⟩
      rintro _ ⟨j, t, ht, ht', rfl⟩
      let s := (j : ℝ) + 5/4
      have mem (u : ℝ) (hu : u ∈ Ico s (s+3/4)) :
          ψ j u ∈ Model.late ψ (5/4) :=
        ⟨j, u, hu.1, by unfold s at hu; linarith [hu.2], rfl⟩
      have sub : Ico s (s+3/4) ⊆ Ici 0 :=
        fun _ hu => (add_nonneg (Nat.cast_nonneg j) (by norm_num : (0:ℝ) ≤ 5/4)).trans hu.1
      exact hK (ψ j) _ (sol j) s sub (fun u hu => hf _ (mem u hu))
        (fun u hu => by rw [← same]; exact hg _ (mem u hu)) t
        ⟨by unfold s; linarith, by unfold s; linarith⟩
    constructor
    · intro k
      obtain ⟨K, hK⟩ := aux k
      exact ⟨K, fun h hm => (hK h hm).1⟩
    · obtain ⟨_, hK⟩ := aux 0
      exact ⟨D, fun h hm => (hK h hm).2⟩

end PCF.Flow
