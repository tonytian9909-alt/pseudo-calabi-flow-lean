module

public import Kahler.RealInterpolation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Integrating polynomials of uniformly bounded degree

It is enough to know integrability at positive parameters below one.
A fixed set of sample points computes all coefficients and all values
of the integral, including those outside the sampling interval.
-/
@[expose] public section
namespace Kahler
open Polynomial MeasureTheory

theorem exists_polynomial_integral {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {n : ℕ} {p : X → ℝ[X]} (deg : ∀ x, (p x).natDegree ≤ n)
    (int : ∀ t : ℝ, t ∈ Set.Ioo 0 1 → Integrable (fun x => (p x).eval t) μ) :
    ∃ q : ℝ[X], q.natDegree ≤ n ∧ (∀ t : ℝ, q.eval t = ∫ x, (p x).eval t ∂μ) ∧
      ∀ k : ℕ, q.coeff k = ∫ x, (p x).coeff k ∂μ := by
  obtain ⟨t,w,mem,coeff,interp,value⟩ := exists_real_samples n zero_lt_one
  obtain ⟨q,hq,nodes⟩ := interp (fun i => ∫ x, (p x).eval (t i) ∂μ)
  have exchange (L : ℝ[X] → ℝ) (c : Fin (n+1) → ℝ)
      (rep : ∀ r : ℝ[X], r.natDegree ≤ n → L r = ∑ i, c i * r.eval (t i)) :
      L q = ∫ x, L (p x) ∂μ := by
    rw [rep q hq, show (fun x => L (p x)) = (fun x => ∑ i, c i * (p x).eval (t i))
      from funext fun x => rep (p x) (deg x)]
    rw [integral_finsetSum _ (f := fun i x => c i * (p x).eval (t i))
      (fun i _ => (int _ (mem i)).const_mul _)]
    exact Finset.sum_congr rfl fun i _ => by rw [nodes, integral_const_mul]
  refine ⟨q,hq,fun s => ?_,fun k => exchange (fun r => r.coeff k) (w k)
    (fun r hr => coeff r hr k)⟩
  obtain ⟨c,rep⟩ := value s
  exact exchange (fun r => r.eval s) c rep

end Kahler
