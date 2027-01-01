module

public import Kahler.Wedge
import Mathlib.Tactic.Ring

/-! # Comparisons of two diagonal metrics on covectors

The coordinates can take values in any real inner product space, in
particular the complex numbers viewed as a real inner product space.
-/
@[expose] public section
namespace Kahler.Wedge

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i)

include ha hb

/-- The trace of the relative form controls its largest eigenvalue. -/
theorem metric_compare (v : ι → E) :
    metric a v v ≤ (∑ i, a i / b i) * metric b v v := by
  unfold metric
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ real_inner_self_nonneg
  exact (div_le_iff₀ (hb i)).mp
    (Finset.single_le_sum (f := fun j => a j / b j)
      (fun j _ => div_nonneg (ha j) (hb j).le) (Finset.mem_univ i))

/-- Compare only the second factor. The first can be a lower-order
background gradient controlled by a separate estimate. -/
theorem metric_gram_one (v w : ι → E) :
    metric a v w ^ 2 ≤ metric a v v * ((∑ i, a i / b i) * metric b w w) :=
  (metric_gram ha v w).trans
    (mul_le_mul_of_nonneg_left (metric_compare ha hb w) (metric_nonneg ha v))

/-- Both factors compared in the same direction. -/
theorem metric_gram_both (v w : ι → E) :
    metric a v w ^ 2 ≤ (∑ i, a i / b i)^2 * (metric b v v * metric b w w) := by
  have h := metric_compare ha hb w
  exact (metric_gram_one ha hb v w).trans
    ((mul_le_mul_of_nonneg_right (metric_compare ha hb v) ((metric_nonneg ha w).trans h)).trans
      (le_of_eq (by ring)))

end Kahler.Wedge
