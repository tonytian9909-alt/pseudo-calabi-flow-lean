module

public import Kahler.ChartConvergence
public import Kahler.CoverShrink
import Mathlib.Tactic.Choose

/-! # A single prefactor on a finite cover

Choose an open shrinking once and bound derivatives on the closures
inside the original charts. The potential and metric can be evaluated
at different points, orders and charts. No bound on an entire open
coordinate domain is needed.
-/
@[expose] public section
namespace Kahler.ComplexCover
open Set
open scoped Matrix.Norms.Operator

variable {I κ X : Type*} [Fintype I] [DecidableEq I] [TopologicalSpace X]
  {a : ComplexCover I κ X} {b : a.Potential} {U : ℝ → X → ℝ} {ψ : X → ℝ} {δ s : ℝ}

/-- The two groups of derivatives have separate suprema. The sum
costs at most twice the common pointwise estimate. -/
def Shrink.UniformRate (r : a.Shrink) (b : a.Potential) (U : ℝ → X → ℝ)
    (ψ : X → ℝ) (δ s : ℝ) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ s, ∀ {u v : a.Potential},
    b.Represents u (U t) → b.Represents v ψ →
    ∀ i j, ∀ y ∈ closure (r.atlas.e i).source, ∀ z ∈ closure (r.atlas.e j).source,
    ∀ m ≤ k+2, ∀ l ≤ k,
      ‖iteratedFDeriv ℝ m ((U t - ψ) ∘ a.e i) y‖ +
        ‖iteratedFDeriv ℝ l (u.metric j - v.metric j) z‖ ≤ C * Real.exp (-δ * t)

theorem Potential.ExponentialFrom.uniform [Finite κ] [CompactSpace X]
    (h : b.ExponentialFrom U ψ δ s) (r : a.Shrink) : r.UniformRate b U ψ δ s := by
  intro k
  choose C _ cap using fun i =>
    h.2 k i _ (r.compact_source i).1 (r.compact_source i).2
  obtain ⟨B,bound⟩ := (finite_range C).bddAbove
  let A := max 0 B
  have ha : 0 ≤ A := le_max_left _ _
  refine ⟨A+A,add_nonneg ha ha,fun t ht {u v} p q i j y hy z hz m hm l hl => ?_⟩
  have cost (i : κ) : C i * Real.exp (-δ*t) ≤ A * Real.exp (-δ*t) :=
    mul_le_mul_of_nonneg_right ((bound (mem_range_self i)).trans (le_max_right _ _))
      (Real.exp_pos _).le
  rw [add_mul]
  exact add_le_add
    ((le_add_of_nonneg_right (norm_nonneg _)).trans ((cap i t ht p q m hm l hl y hy).trans (cost i)))
    ((le_add_of_nonneg_left (norm_nonneg _)).trans ((cap j t ht p q m hm l hl z hz).trans (cost j)))

end Kahler.ComplexCover
