module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith

/-! # Propagation on overlapping stability windows

Each restart gives control for two steps and a stronger property on
the second step. The next restart may use the whole history of that
property from the first positive step through the new initial time.
-/
@[expose] public section
namespace PCF.ParabolicTheory.Stability
open Set

/-- The old window contains the next restart time. The new window
supplies the missing right endpoint of the previous half-open interval. -/
theorem propagate_windows {τ : ℝ} (ht : 0 < τ) {P Q R : ℝ → Prop} (init : P 0)
    (window : ∀ s, 0 ≤ s → P s →
      (∀ t ∈ Ico s (s+2*τ), R t) ∧ (∀ t ∈ Ico (s+τ) (s+2*τ), Q t))
    (improve : ∀ t, τ ≤ t → (∀ u ∈ Icc τ t, Q u) → P t) :
    (∀ t, 0 ≤ t → R t) ∧ ∀ t, τ ≤ t → Q t := by
  have first := window 0 le_rfl init
  have history (j : ℕ) : ∀ t ∈ Ico τ (j*τ + 2*τ), Q t := by
    induction j with
    | zero => simpa only [Nat.cast_zero, zero_mul, zero_add] using first.2
    | succ j ih =>
      have step : τ ≤ j*τ + τ :=
        le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) ht.le)
      have ready := improve _ step fun u hu => ih u ⟨hu.1, by linarith [hu.2]⟩
      have late := (window _ (ht.le.trans step) ready).2
      rw [Nat.cast_succ, add_mul, one_mul]
      intro t h
      rcases lt_or_ge t (j*τ + 2*τ) with early | after
      · exact ih t ⟨h.1,early⟩
      · exact late t ⟨by linarith,h.2⟩
  have tail (t : ℝ) (h : τ ≤ t) : Q t := by
    obtain ⟨j,hj⟩ := exists_nat_gt (t / τ)
    exact history j t ⟨h,by linarith [(div_lt_iff₀ ht).mp hj]⟩
  refine ⟨fun t h => ?_,tail⟩
  rcases lt_or_ge t τ with early | late
  · exact first.1 t ⟨h,by linarith⟩
  · have ready := improve t late fun u hu => tail u hu.1
    exact (window t h ready).1 t ⟨le_rfl,by linarith⟩

open Filter
open scoped Topology

/-- Staying in a prescribed ball after a sufficiently close return
upgrades cofinal subsequential convergence to convergence. -/
theorem tendsto_of_stable_return {I T Z : Type*} [Preorder T] [PseudoMetricSpace Z]
    {L : Filter I} [L.NeBot] {f : T → Z} {z : Z} {σ : I → T} (start : T)
    (stay : ∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧ ∀ s, start ≤ s → dist (f s) z ≤ ε →
      ∀ t, s ≤ t → dist (f t) z < η)
    (late : Tendsto σ L atTop) (ret : Tendsto (f ∘ σ) L (𝓝 z)) :
    Tendsto f atTop (𝓝 z) := by
  refine Metric.tendsto_nhds.mpr fun η he => ?_
  obtain ⟨ε,hε,control⟩ := stay η he
  obtain ⟨i,hi,small⟩ := ((late.eventually (eventually_ge_atTop start)).and
    (Metric.tendsto_nhds.mp ret ε hε)).exists
  exact (eventually_ge_atTop (σ i)).mono (control _ hi small.le)

end PCF.ParabolicTheory.Stability
