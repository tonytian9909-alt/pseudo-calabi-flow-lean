module

public import Kahler.RealMetricFrame
public import Kahler.FrameTensorNorm
import Kahler.BasisMultilinear
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! # Operator norms from Hilbert–Schmidt norms of covariant tensors

Parseval in each slot and Cauchy–Schwarz on the component array give a
comparison with no dimension factor. Only an upper bound on the metric
is needed in this direction. The frame can vary arbitrarily with the point.
-/

@[expose] public section
namespace Kahler.Covariant
open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace IsFrame
variable {B : E →L[ℝ] E →L[ℝ] ℝ} {e : Fin (finrank ℝ E) → E} {k : ℕ}

theorem sum_sq_repr (h : IsFrame B e) (x : E) :
    (∑ i, (h.basis.repr x i) ^ 2) = B x x := by
  have eq := congrArg (B.flip x) (h.sum_repr x)
  rw [map_sum] at eq
  simpa only [map_smul, ContinuousLinearMap.flip_apply, smul_eq_mul, h.repr, sq] using eq

theorem norm_apply_le_frameNorm (h : IsFrame B e) (T : E [×k]→L[ℝ] ℝ) (x : Fin k → E) :
    ‖T x‖ ≤ (∏ i, Real.sqrt (B (x i) (x i))) * frameNorm T e := by
  let w := fun p : Fin k → Fin (finrank ℝ E) => ∏ i, h.basis.repr (x i) (p i)
  have expansion : T x = ∑ p, w p * T (e ∘ p) := by
    have same : ⇑h.basis = e := funext h.basis_apply
    simpa only [same, smul_eq_mul] using apply_eq_sum_basis h.basis T x
  have norm : (∑ p, (w p) ^ 2) = ∏ i, B (x i) (x i) := by
    simp only [w, ← Finset.prod_pow, ← h.sum_sq_repr]
    exact (Fintype.prod_sum (κ := fun _ : Fin k => Fin (finrank ℝ E))
      (fun i j => (h.basis.repr (x i) j) ^ 2)).symm
  have pos (i) : 0 ≤ B (x i) (x i) := by
    rw [← h.sum_sq_repr]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (fun p => T (e ∘ p))
  rw [← expansion, norm] at cs
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  refine (Real.sqrt_le_sqrt cs).trans_eq ?_
  rw [Real.sqrt_mul (Finset.prod_nonneg (fun i _ => pos i)),
    Real.sqrt_prod _ (fun i _ => pos i)]
  rfl

theorem opNorm_le_frameNorm (h : IsFrame B e) (T : E [×k]→L[ℝ] ℝ) :
    ‖T‖ ≤ (Real.sqrt ‖B‖) ^ k * frameNorm T e := by
  have hf : 0 ≤ frameNorm T e := Real.sqrt_nonneg _
  refine T.opNorm_le_bound (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) hf) fun x => ?_
  refine (h.norm_apply_le_frameNorm T x).trans ?_
  rw [mul_right_comm ((Real.sqrt ‖B‖) ^ k)]
  apply mul_le_mul_of_nonneg_right _ hf
  calc
    _ ≤ ∏ i, Real.sqrt ‖B‖ * ‖x i‖ := by
      refine Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) fun i _ => ?_
      have bound := (le_abs_self _).trans (B.le_opNorm₂ (x i) (x i))
      rw [mul_assoc, ← sq] at bound
      exact (Real.sqrt_le_sqrt bound).trans_eq (by
        rw [Real.sqrt_mul (norm_nonneg B), Real.sqrt_sq (norm_nonneg _)])
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end IsFrame

/-- The same constant controls all tensors and frames of the given order,
including order zero and the case of an empty compact set. -/
theorem uniform_opNorm_le_frameNorm {X : Type*} [TopologicalSpace X]
    {K : Set X} {B : X → E →L[ℝ] E →L[ℝ] ℝ} (k : ℕ) (hK : IsCompact K)
    (reg : ContinuousOn B K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ e : Fin (finrank ℝ E) → E, IsFrame (B x) e →
      ∀ T : E [×k]→L[ℝ] ℝ, ‖T‖ ≤ C * frameNorm T e := by
  obtain ⟨M,bound⟩ := hK.exists_bound_of_continuousOn (f := B) reg
  refine ⟨(Real.sqrt M) ^ k, pow_nonneg (Real.sqrt_nonneg _) _, fun x hx e he T => ?_⟩
  exact (he.opNorm_le_frameNorm T).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (bound x hx)) k)
    (Real.sqrt_nonneg _))

end Kahler.Covariant
