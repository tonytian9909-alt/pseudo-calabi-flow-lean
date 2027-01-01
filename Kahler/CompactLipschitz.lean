module

public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-! # A common Lipschitz constant on the Banach unit ball

The target need not be proper. Apply uniform boundedness to normalized
differences of point evaluations.
-/
@[expose] public section
namespace Kahler
open Set Metric
open scoped NNReal

variable {X B E : Type*} [MetricSpace X] [NormedAddCommGroup B]

variable [NormedSpace ℝ B]

private theorem quotient_bound_iff (f : X → B) (K : ℝ≥0) :
    (∀ p : X × X, ‖(dist p.1 p.2)⁻¹ • (f p.1 - f p.2)‖ ≤ K) ↔ LipschitzWith K f := by
  have eq (x y : X) : ‖(dist x y)⁻¹ • (f x - f y)‖ ≤ K ↔
      dist (f x) (f y) ≤ K * dist x y := by
    by_cases h : x = y
    · simp [h]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr dist_nonneg),
      inv_mul_le_iff₀ (dist_pos.mpr h), mul_comm, dist_eq_norm_sub (f x)]
  exact ⟨fun h => LipschitzWith.of_dist_le_mul fun x y => (eq x y).mp (h (x,y)),
    fun h p => (eq _ _).mpr (h.dist_le_mul _ _)⟩

theorem uniform_lipschitz [CompactSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] C(X,B)) (h : ∀ v, ∃ K, LipschitzWith K (T v)) :
    ∃ K : ℝ≥0, ∀ v, ‖v‖ ≤ 1 → LipschitzWith K (T v) := by
  let eval (x : X) : C(X, B) →L[ℝ] B := ContinuousMap.evalCLM ℝ x
  let Q (p : X × X) : E →L[ℝ] B :=
    (dist p.1 p.2)⁻¹ • ((eval p.1 - eval p.2).comp T)
  have bounds (v : E) : ∃ C : ℝ, ∀ p, ‖Q p v‖ ≤ C := by
    obtain ⟨K, hK⟩ := h v
    exact ⟨K, (quotient_bound_iff _ _).mpr hK⟩
  obtain ⟨C, cap⟩ := banach_steinhaus bounds
  refine ⟨C.toNNReal, fun v hv => (quotient_bound_iff _ _).mp fun p => ?_⟩
  exact ((Q p).le_opNorm v).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hv).trans ((cap p).trans (Real.le_coe_toNNReal C)))

end Kahler
