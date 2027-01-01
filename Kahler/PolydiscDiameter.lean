module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Euclidean diameter of a coordinate polydisc -/
@[expose] public section
namespace Kahler

/-- A sup norm ball of radius at most one has Euclidean diameter at most 2√n. -/
theorem polydisc_diameter {ι : Type*} [Fintype ι] {z x y : ι → ℂ} {R : ℝ}
    (hr : R ≤ 1) (hx : x ∈ Metric.ball z R) (hy : y ∈ Metric.ball z R) :
    dist (WithLp.toLp 2 x : EuclideanSpace ℂ ι) (WithLp.toLp 2 y) ≤
      2 * Real.sqrt (Fintype.card ι) := by
  have bound : dist x y ≤ 2 := by
    rw [← one_add_one_eq_two]
    exact (dist_triangle_right x y z).trans (add_le_add
      ((Metric.mem_ball.mp hx).le.trans hr) ((Metric.mem_ball.mp hy).le.trans hr))
  rw [EuclideanSpace.dist_eq]
  calc
    _ ≤ Real.sqrt (∑ _i : ι, (2 : ℝ)^2) := Real.sqrt_le_sqrt
      (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg
        ((dist_le_pi_dist x y i).trans bound) 2)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq zero_le_two]

end Kahler
