module

public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.LinearAlgebra.Basis.Defs

/-! # Multilinear operator norms from basis components

For the upper bound only the coordinate functionals must be contractive.
The reverse estimate on each component uses only the lengths of the
basis vectors. In degree zero the sum has one term.
-/

@[expose] public section
namespace Kahler

variable {I E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {j : ℕ}

/-- Expand the inputs independently, with no symmetry assumption on the map. -/
theorem apply_eq_sum_basis [Fintype I] (b : Module.Basis I ℝ E)
    (T : E [×j]→L[ℝ] B) (x : Fin j → E) :
    T x = ∑ w : Fin j → I, (∏ k, b.repr (x k) (w k)) • T (b ∘ w) := by
  have eq := T.toMultilinearMap.map_sum (α := fun _ => I) (fun k i => b.repr (x k) i • b i)
  simpa only [b.sum_repr, MultilinearMap.map_smul_univ, RingHom.id_apply] using! eq

theorem opNorm_le_sum_basis [Fintype I] (b : Module.Basis I ℝ E)
    (coords : ∀ (x : E) (i : I), ‖b.repr x i‖ ≤ ‖x‖) (T : E [×j]→L[ℝ] B) :
    ‖T‖ ≤ ∑ w : Fin j → I, ‖T (b ∘ w)‖ := by
  refine T.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun x => ?_
  rw [apply_eq_sum_basis b T x, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  rw [norm_smul, norm_prod, mul_comm]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun k _ => coords (x k) (w k))) (norm_nonneg _)

theorem norm_basis_apply_le (b : Module.Basis I ℝ E) (unit : ∀ i, ‖b i‖ ≤ 1)
    (T : E [×j]→L[ℝ] B) (w : Fin j → I) : ‖T (b ∘ w)‖ ≤ ‖T‖ :=
  T.unit_le_opNorm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => unit (w k))

end Kahler
