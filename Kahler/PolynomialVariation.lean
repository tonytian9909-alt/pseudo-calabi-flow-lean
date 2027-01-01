module

public import Kahler.RealInterpolation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! # Coefficients of a one-sided polynomial variation

Differentiating at a boundary parameter only requires the degree bound
on the side where the family is defined. The sampling variable ranges
over positive numbers independently of the variation parameter.
-/
@[expose] public section
namespace Kahler
open Polynomial Set Filter
open scoped Topology

/-- A polynomial representing the derivative of every positive evaluation
also represents the derivative of each coefficient. -/
theorem hasDerivWithinAt_coeff {n : ℕ} {q : ℝ → ℝ[X]} {r : ℝ[X]}
    {U : Set ℝ} {a : ℝ} (ha : a ∈ U)
    (dq : ∀ᶠ s in 𝓝[U] a, (q s).natDegree ≤ n)
    (d : ∀ t : ℝ, 0 < t →
      HasDerivWithinAt (fun s => (q s).eval t) (r.eval t) U a) (k : ℕ) :
    HasDerivWithinAt (fun s => (q s).coeff k) (r.coeff k) U a := by
  obtain ⟨x,w,hx,coeff,_⟩ := exists_real_samples (max n r.natDegree) zero_lt_one
  rw [coeff r (le_max_right _ _) k]
  have h := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
    (d (x i) (hx i).1).const_mul (w k i)
  refine h.congr_of_eventuallyEq_of_mem ?_ ha
  exact dq.mono fun s hs => coeff (q s) (hs.trans (le_max_left _ _)) k

private theorem variation_coeff (p : ℝ[X]) (n : ℕ) (k : ℕ) :
    ((1 + X) * p.derivative - C (n : ℝ) * p).coeff k =
      ((k : ℝ) + 1) * p.coeff (k+1) - ((n : ℝ) - k) * p.coeff k := by
  have h : (X * p.derivative).coeff k = (k : ℝ) * p.coeff k := by
    cases k with
    | zero => simp
    | succ j => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]
  rw [add_mul, one_mul, coeff_sub, coeff_add, h, coeff_C_mul, coeff_derivative]
  ring

/-- Recover the adjacent coefficient in the polynomial relation
`(1+t) p'(t) - n p(t)`. No derivative in the sampling variable is
required of the family `q`. -/
theorem polynomial_variation {n : ℕ} {p : ℝ[X]} {q : ℝ → ℝ[X]}
    (dq : ∀ s ∈ Set.Icc (0:ℝ) 1, (q s).natDegree ≤ n)
    (green : ∀ t : ℝ, 0 < t → HasDerivWithinAt (fun s => (q s).eval t)
      ((1+t)*p.derivative.eval t - (n:ℝ)*p.eval t) (Set.Ici 0) 0) (k : ℕ) :
    HasDerivWithinAt (fun s => (q s).coeff k)
      (((k:ℝ)+1) * p.coeff (k+1) - ((n:ℝ)-k)*p.coeff k) (Set.Ici 0) 0 := by
  rw [← variation_coeff]
  refine hasDerivWithinAt_coeff (n := n) (mem_Ici.mpr le_rfl) ?_ ?_ k
  · exact (eventually_mem_set.mpr (Icc_mem_nhdsGE zero_lt_one)).mono dq
  · intro t ht
    simpa only [eval_sub, eval_mul, eval_add, eval_C, eval_one, eval_X] using green t ht

end Kahler
