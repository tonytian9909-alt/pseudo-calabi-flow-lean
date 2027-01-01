module

public import Kahler.ChartConvergence
import Mathlib.Tactic.Choose

/-! # Extending a spatial exponential rate to the initial time

Compactness supplies a bound for the initial time interval at each fixed
order. The scalar and metric estimates use the same exponent as the tail.
-/

@[expose] public section
namespace Kahler
open Set
open scoped Matrix.Norms.Operator

/-- The tail is measured from time zero. Only the early bound needs
the exponential factor at the joining time. -/
theorem exponential_bound_max {δ s t B C x : ℝ} (hd : 0 ≤ δ) (hC : 0 ≤ C)
    (early : t ≤ s → x ≤ B) (late : s ≤ t → x ≤ C * Real.exp (-δ * t)) :
    x ≤ max (B * Real.exp (δ * s)) C * Real.exp (-δ * t) := by
  rcases le_total t s with h | h
  · refine (early h).trans ?_
    calc
      B = B * Real.exp (δ * s) * Real.exp (-δ * s) := by
        rw [mul_assoc, ← Real.exp_add, ← add_mul, add_neg_cancel, zero_mul, Real.exp_zero, mul_one]
      _ ≤ _ := mul_le_mul (le_max_left _ _)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hd)))
        (Real.exp_pos _).le (hC.trans (le_max_right _ _))
  · exact (late h).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

/-- Bound a finite list of spatial derivatives over a compact set of
parameter-point pairs, assuming joint continuity only of those derivatives. -/
theorem compact_spatial_jets {P E F : Type*} [TopologicalSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set (P × E)} (compact : IsCompact D) (f : P → E → F) (k : ℕ)
    (jets : ∀ j ≤ k, ContinuousOn (fun z : P × E => iteratedFDeriv ℝ j (f z.1) z.2) D) :
    ∃ B : ℝ, ∀ j ≤ k, ∀ z ∈ D, ‖iteratedFDeriv ℝ j (f z.1) z.2‖ ≤ B := by
  choose C cap using fun j : Fin (k+1) =>
    compact.exists_bound_of_continuousOn (jets j.val (Nat.le_of_lt_succ j.isLt))
  obtain ⟨B,hB⟩ := (finite_range C).bddAbove
  refine ⟨B,fun j hj z hz => ?_⟩
  let i : Fin (k+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  exact (cap i z hz).trans (hB (mem_range_self i))

namespace ComplexCover.Potential

variable {I κ X : Type*} [Fintype I] [DecidableEq I] [TopologicalSpace X] [CompactSpace X]
  {a : ComplexCover I κ X} {b : a.Potential} {U : ℝ → X → ℝ} {ψ : X → ℝ} {δ : ℝ}

/-- Extend the time-one rate without changing the limiting potential or exponent.
Metric differences cost two spatial derivatives of the scalar differences. -/
theorem ExponentialFrom.from_zero (late : b.ExponentialFrom U ψ δ 1) (hd : 0 < δ)
    (reg : ∀ t ∈ Icc (0:ℝ) 1, a.SmoothScalar (U t - ψ))
    (ct : ContinuousOn (fun z : ℝ × X => U z.1 z.2 - ψ z.2) (Icc (0:ℝ) 1 ×ˢ univ))
    (jets : ∀ i k, ContinuousOn (fun z : ℝ × (I → ℂ) =>
      iteratedFDeriv ℝ k ((U z.1 - ψ) ∘ a.e i) z.2) (Icc (0:ℝ) 1 ×ˢ (a.e i).source)) :
    b.ExponentialFrom U ψ δ 0 := by
  constructor
  · obtain ⟨B,cap⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn ct
    obtain ⟨C,hC,tail⟩ := late.1
    refine ⟨max (B * Real.exp (δ * 1)) C,hC.trans (le_max_right _ _),fun t ht x =>
      exponential_bound_max hd.le hC (fun h => ?_) (fun h => tail t h x)⟩
    exact cap (t,x) ⟨⟨ht,h⟩,mem_univ _⟩
  · intro k i K compact sub
    obtain ⟨B,cap⟩ := compact_spatial_jets (isCompact_Icc.prod compact)
      (fun t => (U t - ψ) ∘ a.e i) (k+2)
      (fun j _ => (jets i j).mono (prod_mono Subset.rfl sub))
    obtain ⟨C,hC,tail⟩ := late.2 k i K compact sub
    let D := B + (Fintype.card I : ℝ) * B
    refine ⟨max (D * Real.exp (δ * 1)) C,hC.trans (le_max_right _ _),
      fun t ht {_ _} p q j hj l hl y hy =>
        exponential_bound_max hd.le hC (fun h => ?_) (fun h => tail t h p q j hj l hl y hy)⟩
    have hs : t ∈ Icc (0:ℝ) 1 := ⟨ht,h⟩
    exact add_le_add (cap j hj (t,y) ⟨hs,hy⟩)
      (((q.diff p).metric_derivative (reg t hs) (sub hy) l).trans
        (mul_le_mul_of_nonneg_left (cap _ (Nat.add_le_add_right hl 2) (t,y) ⟨hs,hy⟩)
          (Nat.cast_nonneg _)))

end ComplexCover.Potential
end Kahler
