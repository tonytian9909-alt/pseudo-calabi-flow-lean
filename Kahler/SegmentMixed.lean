module

public import Kahler.MixedPencil
public import Kahler.BernsteinExpansion

/-! # Volume on a segment from the mixed powers of its endpoints

The determinant pencil is parametrized by a nonnegative slope. Passing
to a convex parameter restores the complementary power of the first
endpoint. The coefficients already include the binomial factors.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Polynomial Set

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {a : ComplexCover ι κ M}
  (b u : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

local notation "n" => Fintype.card ι

theorem segment_integral_polynomial [Countable κ] (f : C(M,ℝ)) {s : ℝ} (hs : s ∈ Ico 0 1) :
    (∫ x, f x ∂(b.segment u s).volume ν) =
      (1-s)^n * (b.testedPolynomial u ν f).eval (s/(1-s)) :=
  homogeneous_eval_of_slope (f := fun t => ∫ x, f x ∂(b.segment u t).volume ν)
    (b.testedPolynomial_eval u ν f) hs

/-- No common cohomology class is needed for the unnormalized expansion. -/
theorem segment_integral_mixed [Countable κ] (f : C(M,ℝ)) {s : ℝ} (hs : s ∈ Ico 0 1) :
    (∫ x, f x ∂(b.segment u s).volume ν) =
      ∑ k ∈ Finset.range (n+1), b.mixedPower u ν k f * (s^k * (1-s)^(n-k)) := by
  rw [segment_integral_polynomial _ _ _ _ hs]
  exact homogeneous_eval_eq_sum (b.testedPolynomial_degree u ν f) hs.2.ne

variable [Fintype κ] {b u} {φ : M → ℝ}

/-- In a fixed class every mixed volume of a constant has the same mass
after removing the binomial multiplicity. -/
theorem Represents.mixedPower_const (p : b.Represents u φ) (w : a.Partition) (c : ℝ) (k : ℕ) :
    b.mixedPower u ν k (ContinuousMap.const M c) =
      ((b.volume ν).real univ * c) * (Nat.choose n k : ℝ) := by
  have eq : b.testedPolynomial u ν (ContinuousMap.const M c) =
      Polynomial.C ((b.volume ν).real univ * c) * (1 + X)^n := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.Ioi_infinite (0:ℝ)).mono ?_
    intro x hx
    have pos : 0 < x := hx
    change Polynomial.eval x _ = Polynomial.eval x _
    rw [testedPolynomial_eval _ _ _ _ _ pos.le, volumePencil,
      eval_mul, eval_C, eval_pow, eval_add, eval_one, eval_X]
    simp only [ContinuousMap.const_apply, integral_const, smul_eq_mul,
      ← (p.segment (pencil_parameter pos.le)).mass_real w ν, mul_comm ((b.volume ν).real univ * c)]
  rw [mixedPower, eq, coeff_C_mul, coeff_one_add_X_pow]

end Kahler.ComplexCover.Potential
