module

public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! # Iterated covariant derivatives in real coordinates

The connection acts on each covariant slot. Differentiating simultaneous
precomposition at the identity gives this action as a bounded bilinear
operator, including for scalar fields (zero slots). The new derivative
slot is always placed first.
-/
@[expose] public section
noncomputable section
namespace Kahler.Covariant
open ContinuousMultilinearMap

abbrev Tensor (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) :=
  E [×m]→L[ℝ] ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

-- Cache the canonical normed structures for nested operator spaces.
-- Users of the bundled operator norm can opt into the same instances.
namespace TensorNorms
scoped instance : NormedAddCommGroup (Tensor E m) := inferInstance
scoped instance : NormedSpace ℝ (Tensor E m) := inferInstance
scoped instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
scoped instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
scoped instance : NormedAddCommGroup (Tensor E m →L[ℝ] E →L[ℝ] Tensor E m) := inferInstance
scoped instance : NormedSpace ℝ (Tensor E m →L[ℝ] E →L[ℝ] Tensor E m) := inferInstance
end TensorNorms
open scoped TensorNorms

/-- The sum of the connection terms before subtraction. The bundled
multilinear composition is continuous without finite dimensionality. -/
def correction (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) :
    (E →L[ℝ] E →L[ℝ] E) →L[ℝ] Tensor E m →L[ℝ] E →L[ℝ] Tensor E m :=
  let pull := compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin m => E) (fun _ => E) ℝ
  let diag : (E →L[ℝ] E) →L[ℝ] (Fin m → E →L[ℝ] E) :=
    ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ _
  ((pull.linearDeriv (fun _ => ContinuousLinearMap.id ℝ E)).comp diag).precompL E

theorem correction_apply (A : E →L[ℝ] E →L[ℝ] E) (T : Tensor E m) (u : E) (v : Fin m → E) :
    correction E m A T u v = ∑ i, T (Function.update v i (A u (v i))) := by
  simp only [correction, ContinuousLinearMap.precompL_apply, ContinuousLinearMap.comp_apply,
    linearDeriv_apply, ContinuousLinearMap.pi_apply, ContinuousLinearMap.id_apply,
    sum_apply, compContinuousLinearMapContinuousMultilinear_apply_apply,
    compContinuousLinearMap_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg T (funext fun j => ?_)
  exact Function.apply_update (fun k (L : E →L[ℝ] E) => L (v k))
    (fun _ => ContinuousLinearMap.id ℝ E) i (A u) j

/-- Each slot contributes at most one unit of operator norm. -/
theorem norm_correction_le (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) :
    ‖correction E m‖ ≤ (m : ℝ) := by
  unfold correction
  refine (ContinuousLinearMap.norm_precompL_le E _).trans ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg _) fun A => ?_
  rw [ContinuousLinearMap.comp_apply, linearDeriv_apply]
  refine (norm_sum_le _ _).trans ?_
  have card : (∑ _ : Fin m, ‖A‖) = (m : ℝ) * ‖A‖ := by simp
  rw [← card]
  refine Finset.sum_le_sum fun i hi => ?_
  let id : Fin m → E →L[ℝ] E := fun _ => ContinuousLinearMap.id ℝ E
  refine (norm_compContinuousLinearMapL_le ℝ (Function.update id i A)).trans ?_
  have e : (fun j => ‖Function.update id i A j‖) = Function.update (fun j => ‖id j‖) i ‖A‖ :=
    funext (Function.apply_update (fun _ (L : E →L[ℝ] E) => ‖L‖) id i A)
  rw [e, Finset.prod_update_of_mem hi]
  exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun _ _ => ContinuousLinearMap.norm_id_le)

variable (Γ : E → E →L[ℝ] E →L[ℝ] E) (T : E → Tensor E m)

/-- The coordinate formula for the covariant derivative of an m-tensor. -/
def derivative (x : E) : Tensor E (m+1) :=
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+1) => E) ℝ).symm
    (fderiv ℝ T x - correction E m (Γ x) (T x))

theorem derivative_apply (x : E) (v : Fin (m+1) → E) :
    derivative Γ T x v = fderiv ℝ T x (v 0) (Fin.tail v) -
      ∑ i, T x (Function.update (Fin.tail v) i (Γ x (v 0) (Fin.tail v i))) := by
  rw [← correction_apply]
  rfl

theorem derivative_cons (x u : E) (v : Fin m → E) :
    derivative Γ T x (Fin.cons u v) =
      fderiv ℝ T x u v - ∑ i, T x (Function.update v i (Γ x u (v i))) := by
  rw [derivative_apply, Fin.cons_zero, Fin.tail_cons]

theorem norm_derivative (x : E) :
    ‖derivative Γ T x‖ = ‖fderiv ℝ T x - correction E m (Γ x) (T x)‖ :=
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+1) => E) ℝ).symm.norm_map _

theorem norm_derivative_le (x : E) :
    ‖derivative Γ T x‖ ≤ ‖fderiv ℝ T x‖ + (m : ℝ) * ‖Γ x‖ * ‖T x‖ := by
  rw [norm_derivative]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl
    ((correction E m (Γ x)).le_of_opNorm_le
      ((correction E m).le_of_opNorm_le (norm_correction_le E m) (Γ x)) (T x)))

/-- At each step the connection acts on all preceding derivative slots too. -/
def iterated : (k : ℕ) → E → Tensor E (m+k)
  | 0 => T
  | k+1 => derivative Γ (iterated k)

@[simp] theorem iterated_zero : iterated Γ T 0 = T := rfl

theorem iterated_succ (k : ℕ) : iterated Γ T (k+1) = derivative Γ (iterated Γ T k) := rfl

end Kahler.Covariant
