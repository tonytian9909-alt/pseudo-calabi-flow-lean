module
public import Kahler.IntegralCoefficients
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Differentiation of polynomial integrals from positive samples

The degree is bounded uniformly. The sample hypothesis gives integrable
coefficients even when the derivative formula involves a matrix inverse
unbounded at the boundary of the domain.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Polynomial Filter

theorem hasDerivAt_integral_of_polynomial {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {F : ℝ → E → ℝ} {f : E → ℝ} {n : ℕ} {s : ℝ}
    (poly : ∀ x, ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ t, F t x = p.eval t)
    (int : ∀ t, 0 < t → Integrable (F t) μ)
    (der : ∀ᵐ x ∂μ, HasDerivAt (fun t => F t x) (f x) s) :
    HasDerivAt (fun t => ∫ x, F t x ∂μ) (∫ x, f x ∂μ) s := by
  let p (x : E) := (poly x).choose
  have deg (x) : (p x).natDegree ≤ n := (poly x).choose_spec.1
  have val (t) : F t = fun x => (p x).eval t := funext fun x => (poly x).choose_spec.2 t
  have coef := integrable_coeff_of_eval (μ := μ) (p := p) (Eventually.of_forall deg)
    (fun t ht => (val t) ▸ int t ht)
  let r := Finset.range (n+1)
  have expansion (x : E) (t : ℝ) : F t x = ∑ i ∈ r, (p x).coeff i * t ^ i :=
    ((poly x).choose_spec.2 t).trans (eval_eq_sum_range' (Nat.lt_succ_of_le (deg x)) t)
  have d : f =ᵐ[μ] fun x => ∑ i ∈ r, (p x).coeff i * (i * s ^ (i-1)) := by
    filter_upwards [der] with x hx
    exact hx.unique ((HasDerivAt.fun_sum (u := r) fun i _ =>
      (hasDerivAt_pow i s).const_mul ((p x).coeff i)).congr_of_eventuallyEq
        (Eventually.of_forall (expansion x)))
  rw [integral_congr_ae d, integral_finsetSum r (fun i _ => (coef i).mul_const _)]
  simp only [integral_mul_const]
  refine (HasDerivAt.fun_sum (u := r) fun i _ =>
    (hasDerivAt_pow i s).const_mul (∫ x, (p x).coeff i ∂μ)).congr_of_eventuallyEq ?_
  refine Eventually.of_forall fun t => ?_
  simp only [expansion,integral_finsetSum r (fun i _ => (coef i).mul_const (t^i)),
    integral_mul_const]

end Kahler
