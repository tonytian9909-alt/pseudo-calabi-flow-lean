module

public import Kahler.RealInterpolation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Coefficient extraction for integrable polynomial identities

For local mixed Hessian calculations the degree bound need only hold
almost everywhere on a chart. Values at strictly positive parameters
suffice, including when the form at zero is singular.
-/
@[expose] public section
namespace Kahler
open Polynomial MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {n : ℕ} {p : X → ℝ[X]}
  (deg : ∀ᵐ x ∂μ, (p x).natDegree ≤ n)
  (hi : ∀ t : ℝ, 0 < t → Integrable (fun x => (p x).eval t) μ)

include deg hi

/-- The same linear combination of positive samples proves integrability
and computes the integral. No measurability of a polynomial-valued map
or chosen representatives off the integration domain is required. -/
theorem integral_coeff_samples (k : ℕ) :
    Integrable (fun x => (p x).coeff k) μ ∧
      ∀ q : ℝ[X], q.natDegree ≤ n →
        (∀ t : ℝ, 0 < t → (∫ x, (p x).eval t ∂μ) = q.eval t) →
        (∫ x, (p x).coeff k ∂μ) = q.coeff k := by
  obtain ⟨t,w,mem,coeff,_⟩ := exists_real_samples n zero_lt_one
  let f (i : Fin (n+1)) (x : X) := w k i * (p x).eval (t i)
  have int (i) (_ : i ∈ Finset.univ) : Integrable (f i) μ :=
    (hi _ (mem i).1).const_mul _
  have eq : (fun x => (p x).coeff k) =ᵐ[μ] fun x => ∑ i, f i x :=
    deg.mono fun x hx => coeff _ hx k
  refine ⟨(integrable_finsetSum _ int).congr eq.symm,fun q hq ev => ?_⟩
  rw [integral_congr_ae eq,integral_finsetSum _ int,coeff q hq k]
  dsimp only [f]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul,ev _ (mem i).1]

theorem integrable_coeff_of_eval (k : ℕ) : Integrable (fun x => (p x).coeff k) μ :=
  (integral_coeff_samples deg hi k).1

theorem integral_coeff_eq_zero_of_eval
    (hz : ∀ t : ℝ, 0 < t → (∫ x, (p x).eval t ∂μ) = 0) (k : ℕ) :
    (∫ x, (p x).coeff k ∂μ) = 0 := by
  simpa only [coeff_zero] using (integral_coeff_samples deg hi k).2 0 (by simp)
    (fun t ht => (hz t ht).trans (eval_zero (x := t)).symm)

end Kahler
