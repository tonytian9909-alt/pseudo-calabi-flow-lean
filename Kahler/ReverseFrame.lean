module

public import Kahler.FixedMetricBounds
public import Kahler.Covariant.ReverseCovariant
public import Kahler.FrameOperatorBound
public import Kahler.MetricTensor
import Mathlib.Tactic.Choose

/-! # Ordinary derivatives from intrinsic bounds in one frame

The coefficient is chosen on a compact subdomain before choosing a
field, a frame at the evaluation point, or a point-dependent bound.
The same comparison thus applies to both integral and supremum norms.
-/
@[expose] public section
namespace Kahler.Covariant
open Module Set
open scoped ContDiff TensorNorms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {U K : Set E} {B : E → E →L[ℝ] E →L[ℝ] ℝ}

variable (op : IsOpen U) (reg : ContDiffOn ℝ ∞ B U)
  (pos : ∀ x ∈ U, ∀ v : E, v ≠ 0 → 0 < B x v v)
  (comp : IsCompact K) (inside : K ⊆ U)
include op reg pos comp inside

theorem ordinary_bound_of_frame (m k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : E → Tensor E m, ContDiffOn ℝ ∞ T U →
      ∀ x ∈ K, ∀ e, IsFrame (B x) e → ∀ A, 0 ≤ A →
      (∀ j ≤ k, normInFrame B T j x e ≤ A) → DerivativeBoundAt T k x (C * A) := by
  have conn : ContDiffOn ℝ ∞ (christoffel B) U := fun x hx =>
    (contDiffAt_christoffel (pos x hx)
      ((reg.contDiffAt (op.mem_nhds hx)).of_le (by simp))).contDiffWithinAt
  obtain ⟨R,hr,ordinary⟩ := ordinary_bound op conn comp inside m k
  choose C nn cap using fun j : Fin (k+1) =>
    uniform_opNorm_le_frameNorm (m+j.val) comp (reg.continuousOn.mono inside)
  obtain ⟨D,le⟩ := (finite_range C).bddAbove
  have hd : 0 ≤ D := (nn 0).trans (le (mem_range_self 0))
  refine ⟨R * D,mul_nonneg hr hd,fun T sm x hx e he A ha bound => ?_⟩
  rw [mul_assoc]
  refine ordinary T sm x hx _ (mul_nonneg hd ha) ?_
  intro j hj
  let i : Fin (k+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  exact (cap i x hx e he (iterated (christoffel B) T j x)).trans
    (mul_le_mul (le (mem_range_self i)) (bound j hj) (Real.sqrt_nonneg _) hd)

theorem scalar_bound_of_frame (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : E → ℝ, ContDiffOn ℝ ∞ f U →
      ∀ x ∈ K, ∀ e, IsFrame (B x) e → ∀ A, 0 ≤ A →
      (∀ j ≤ k, normInFrame B (scalarTensor E ∘ f) j x e ≤ A) →
        DerivativeBoundAt f k x (C * A) := by
  obtain ⟨C,hC,cap⟩ := ordinary_bound_of_frame op reg pos comp inside 0 k
  refine ⟨C,hC,fun f sm x hx e he A ha bound j hj => ?_⟩
  have h := cap _ ((scalarTensor E).contDiff.comp_contDiffOn sm) x hx e he A ha bound j hj
  exact ((continuousMultilinearCurryFin0 ℝ E ℝ).symm.norm_iteratedFDeriv_comp_left
    f x j).symm.trans_le h

end Kahler.Covariant
