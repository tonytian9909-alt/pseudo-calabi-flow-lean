module

public import PCF.Convergence.InteriorDecay

/-! # Exponential convergence from positive restarts

The late estimate fixes the limit and the exponent once. For each earlier
cutoff r we restart at r/2 and use only interior estimates on that solution.
No solution or regularity hypothesis is imposed at the original time zero.
-/
@[expose] public section
namespace PCF.Flow.ParabolicTheory
open Set

variable {H X : Type*} {m : Model H X} {q : Observables H X}
  {err : Errors H} {φ : ℝ → H} {y : H} {r s : ℝ}

theorem PositiveExponential.congr {ψ : ℝ → H} (rate : PositiveExponential err φ y)
    (eq : EqOn φ ψ (Ioi 0)) : PositiveExponential err ψ y := by
  obtain ⟨δ,hd,bound⟩ := rate
  refine ⟨δ,hd,fun a ha k => ?_⟩
  obtain ⟨C,hC,est⟩ := bound a ha k
  refine ⟨C,hC,fun t ht => ?_⟩
  rw [← eq (show t ∈ Ioi (0:ℝ) from ha.trans_le ht)]
  exact est t ht

/-- Reset the exponential clock at any positive cutoff, keeping the same
exponent and the original order-dependent constants. -/
theorem PositiveExponential.tailRate (rate : PositiveExponential err φ y) (hs : 0 < s) :
    TailRate err φ y s := by
  obtain ⟨δ,hd,late⟩ := rate
  refine ⟨δ,hd,fun k => ?_⟩
  obtain ⟨C,hc,bound⟩ := late s hs k
  refine ⟨C,hc,fun t ht => (bound t ht).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (sub_le_self _ hs.le) (neg_nonpos.mpr hd.le))) hc

variable [TopologicalSpace H] [PseudoMetricSpace X]

/-- Extend an arbitrary late rate back to every strictly positive cutoff. -/
theorem TailRate.positive_of_restarts (rate : TailRate err φ y s)
    (limits : Limits m q err) (cmp : Comparison m q err)
    (e : Estimates m) (ext : Continuation m)
    (hr : LCMA.TraceEstimate m.toFamily) (c : CriterionInputs m)
    (high : ContinuationEstimates.Higher m.criterionEquation c.norms q.size q.ellipticity)
    (restart : ∀ a : ℝ, 0 < a → m.Solution (fun t => φ (t+a)) (Ici 0))
    (hy : IsCscK m q y) (hs : 0 < s) : PositiveExponential err φ y := by
  apply rate.positive
  intro r pos k
  obtain ⟨B,hb,bound⟩ := limits.interior_error cmp e ext hr c high
    (restart _ (half_pos pos)) hy (half_pos pos) hs k
  refine ⟨B,hb,fun t ht => ?_⟩
  have mem : t - r/2 ∈ Icc (r/2) s :=
    ⟨le_sub_iff_add_le.mpr ((add_halves r).trans_le ht.1), (sub_le_self _ (half_pos pos).le).trans ht.2⟩
  simpa only [sub_add_cancel] using bound _ mem

/-- A single convergence theorem at the unit restart suffices. Use time
one on that solution, hence time two on the original trajectory. -/
theorem PositiveExponential.of_restart (limits : Limits m q err) (cmp : Comparison m q err)
    (e : Estimates m) (ext : Continuation m)
    (hr : LCMA.TraceEstimate m.toFamily) (c : CriterionInputs m)
    (high : ContinuationEstimates.Higher m.criterionEquation c.norms q.size q.ellipticity)
    (restart : ∀ a : ℝ, 0 < a → m.Solution (fun t => φ (t+a)) (Ici 0))
    (hy : IsCscK m q y) (rate : PositiveExponential err (fun t => φ (t+1)) y) :
    PositiveExponential err φ y := by
  have late : TailRate err φ y (1+1) := (rate.tailRate one_pos).unshift
  exact late.positive_of_restarts limits cmp e ext hr c high restart hy (add_pos one_pos one_pos)

end PCF.Flow.ParabolicTheory
