module

public import Kahler.LichnerowiczBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A background W²,² estimate without a mean condition

The norm uses probability volume, the real gradient and the full real
Hessian. For the complex Laplacian the Green identity contributes twice
the complex Dirichlet energy. The estimate holds in any complex dimension.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b : a.Potential)

theorem normalHessianSq_nonneg (v : M → ℝ) (x : M) : 0 ≤ b.normalHessianSq v x := by
  unfold normalHessianSq
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

/-- The W²,² norm of a classical test in the real background metric.
Only applied to functions with two derivatives in every chart. -/
def sobolevW22 (v : M → ℝ) : ℝ :=
  Real.sqrt ((∫ x, v x ^ 2 ∂b.probability ν) + 2 * b.dirichlet ν v +
    (∫ x, b.normalHessianSq v x ∂b.probability ν))

theorem sobolevW22_sq (v : M → ℝ) :
    (b.sobolevW22 ν v) ^ 2 = (∫ x, v x ^ 2 ∂b.probability ν) + 2 * b.dirichlet ν v +
      (∫ x, b.normalHessianSq v x ∂b.probability ν) :=
  Real.sq_sqrt (add_nonneg (add_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (mul_nonneg (by norm_num) (b.dirichlet_nonneg ν v)))
      (integral_nonneg (b.normalHessianSq_nonneg v)))

variable [CompactSpace M] [Nonempty M]

include w in
theorem twice_dirichlet_le {v : M → ℝ} (hv : a.Twice v) :
    2 * b.dirichlet ν v ≤ (∫ x, v x ^ 2 ∂b.probability ν) +
      ∫ x, (b.laplacian v x)^2 ∂b.probability ν := by
  have int {f : M → ℝ} (h : Continuous f) : Integrable f (b.probability ν) :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have c := a.continuous_test hv
  have d := b.continuous_laplacian hv
  rw [← b.pairing_self w ν hv, pairing, mul_neg, ← neg_mul, ← integral_const_mul,
    ← integral_add (f := fun x => v x ^ 2) (g := fun x => b.laplacian v x ^ 2)
      (int (c.pow 2)) (int (d.pow 2))]
  refine integral_mono (int ((c.mul d).const_mul _)) (int ((c.pow 2).add (d.pow 2))) ?_
  intro x
  dsimp only
  linarith only [sq_nonneg (v x + b.laplacian v x)]

omit [Fintype κ] [MeasurableSpace M] [BorelSpace M] [Nonempty M] in
theorem ricci_size_bound :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x,
      Real.sqrt ((Form.ricci b).contraction (Form.ricci b) b x) ≤ A := by
  have c := ((Form.ricci b).continuous_contraction (Form.ricci b) b).sqrt
  obtain ⟨A,h⟩ := (isCompact_range c).bddAbove
  exact ⟨max 0 A,le_max_left _ _,fun x => (h (Set.mem_range_self x)).trans (le_max_right _ _)⟩

include w in
/-- The curvature bound is fixed before taking the test. In particular
there is no Poincaré constant or spectral gap in this estimate. -/
theorem sobolevW22_sq_le_test4 {A : ℝ} (ha : 0 ≤ A)
    (ric : ∀ x, Real.sqrt ((Form.ricci b).contraction (Form.ricci b) b x) ≤ A)
    (v : a.Test4) :
    (b.sobolevW22 ν v.val)^2 ≤ (5 + A) *
      ((∫ x, v.val x ^ 2 ∂b.probability ν) + ∫ x, (b.laplacian v.val x)^2 ∂b.probability ν) := by
  have d := b.twice_dirichlet_le w ν (Test4.twice v)
  have e := (abs_le.mp (b.laplacian_lichnerowicz_bound w ν v ric)).1
  have z : 0 ≤ ∫ x, v.val x ^ 2 ∂b.probability ν := integral_nonneg fun _ => sq_nonneg _
  rw [b.sobolevW22_sq, b.integral_normalHessianSq w ν v]
  linarith only [z,d,e,mul_le_mul_of_nonneg_left d ha]

omit [CompactSpace M] [Nonempty M] in
theorem sobolevW22_le_of_sq {v : M → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (bound : (b.sobolevW22 ν v)^2 ≤ C *
      ((∫ x, v x ^ 2 ∂b.probability ν) + ∫ x, (b.laplacian v x)^2 ∂b.probability ν)) :
    b.sobolevW22 ν v ≤ Real.sqrt C * (Real.sqrt (∫ x, v x ^ 2 ∂b.probability ν) +
      Real.sqrt (∫ x, (b.laplacian v x)^2 ∂b.probability ν)) := by
  have z : 0 ≤ ∫ x, v x ^ 2 ∂b.probability ν := integral_nonneg fun _ => sq_nonneg _
  have l : 0 ≤ ∫ x, (b.laplacian v x)^2 ∂b.probability ν := integral_nonneg fun _ => sq_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hc,add_sq,Real.sq_sqrt z,Real.sq_sqrt l]
  exact bound.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (le_add_of_nonneg_right (by positivity)) _) hc)

include w in
theorem sobolevW22_bound_test4 :
    ∃ E : ℝ, 0 < E ∧ ∀ v : a.Test4,
      b.sobolevW22 ν v.val ≤ E * (Real.sqrt (∫ x, v.val x ^ 2 ∂b.probability ν) +
        Real.sqrt (∫ x, (b.laplacian v.val x)^2 ∂b.probability ν)) := by
  obtain ⟨A,ha,ric⟩ := b.ricci_size_bound
  refine ⟨Real.sqrt (5 + A),by positivity,fun v => ?_⟩
  exact b.sobolevW22_le_of_sq ν (by positivity) (b.sobolevW22_sq_le_test4 w ν ha ric v)

end Kahler.ComplexCover.Potential
