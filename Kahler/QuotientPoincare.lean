module

public import Kahler.MinimumQuotient
public import Kahler.LocalSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Poincaré from holomorphic approximation

The approximation estimate is a separate obligation. Neither the
variance comparison nor the factor three is required of the solver.
-/
@[expose] public section
namespace Kahler
open MeasureTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- Approximation by a complex quotient, in the real gradient convention.
Only the nonlinear minimization will cost a factor three. -/
def QuotientApproximation (ν : Measure X) (d : X → X → ℝ) (S : Set (X → ℂ))
    (h : X → ℂ) (K : ℝ) : Prop :=
  ∀ z g : X → ℝ, Continuous z → Continuous g → (∀ x, 0 ≤ g x) → SlopeBound d z g →
    ∃ f ∈ S, MemLp (fun x => f x / h x) 2 ν ∧
      (∫ x, ‖(z x : ℂ) - f x / h x‖^2 ∂ν) ≤ K * ∫ x, g x ^ 2 ∂ν

variable [CompactSpace X] [BorelSpace X] {μ : Measure X}
  {φ : X → ℝ} {q : X} {S : Set (X → ℂ)} {j : ℕ} {b c : ℝ} {h : X → ℂ}
  {d : X → X → ℝ}

theorem WeightedMinimum.poincare (r : WeightedMinimum μ φ q S j b h)
    (hb : 0 < b) (hi : b ≤ 1/2) (nz : ∀ᵐ x ∂μ, h x ≠ 0)
    (stable : ∀ f ∈ S, ∀ u : ℂ, (fun x => h x + u * (f x - f q * h x)) ∈ S)
    (app : QuotientApproximation (weightMeasure μ (extremalDensity μ φ q j b h))
      d S h (1/c/2)) :
    SlopePoincare (weightMeasure μ (extremalDensity μ φ q j b h)) d (3*(1/c)/2) := by
  obtain ⟨nn,iw,one,_⟩ := r.normalized
  let _ := weightMeasure_probability nn iw one
  intro z g hz hg nonneg slope
  obtain ⟨f,mem,int,error⟩ := app z g hz hg nonneg slope
  obtain ⟨_,avg,cmp⟩ := r.perturbation hb hi nz (stable f mem) int
  have est := quotient_variance (v := fun x => f x / h x) (p := f q)
    (hz.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) int hi avg cmp
  exact est.trans ((mul_le_mul_of_nonneg_left error (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring))

end Kahler
