module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Extend

/-! # Transposition estimates in a Hilbert space

A bound on two operators on test vectors suffices to transpose against
arbitrary square-integrable data. There is no density assumption on the
range of the first operator, which may miss constants.
-/
@[expose] public section
noncomputable section
namespace Kahler
open LinearMap ContinuousLinearMap
open scoped RealInnerProductSpace InnerProduct

variable {Z H F : Type*} [AddCommGroup Z] [Module ℝ Z]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Extend the map on the range by continuity, then by zero on the
orthogonal complement. This preserves the original norm bound. -/
theorem hilbert_factor (D : Z →ₗ[ℝ] H) (A : Z →ₗ[ℝ] F)
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ z, ‖A z‖ ≤ C * ‖D z‖) :
    ∃ L : H →L[ℝ] F, ‖L‖ ≤ C ∧ (∀ z, L (D z) = A z) ∧
      ∀ e, (∀ z, ⟪D z, e⟫ = 0) → L e = 0 := by
  let U := (LinearMap.range D).topologicalClosure
  let j := D.codRestrict U (fun z =>
    (LinearMap.range D).le_topologicalClosure (LinearMap.mem_range_self D z))
  have hd : DenseRange j := by
    intro x
    apply closure_subtype.mpr
    rw [← Set.range_comp]
    exact x.property
  have b : ∀ z, ‖A z‖ ≤ C * ‖j z‖ := h
  let B := A.extendOfNorm j
  let p := U.orthogonalProjectionOnto
  refine ⟨B.comp p, ?_, ?_, ?_⟩
  · apply (B.opNorm_comp_le p).trans
    exact (mul_le_mul (opNorm_extendOfNorm_le hd hc b)
      U.orthogonalProjectionOnto_norm_le (norm_nonneg p) hc).trans (mul_one _).le
  · intro z
    have e : p (D z) = j z := U.orthogonalProjectionOnto_mem_subspace_eq_self (j z)
    rw [ContinuousLinearMap.comp_apply, e]
    exact LinearMap.extendOfNorm_eq hd ⟨C,b⟩ z
  · intro e he
    have hu : p e = 0 := by
      apply U.orthogonalProjectionOnto_eq_zero_iff.mpr
      intro x hx
      have ht : Set.range D ⊆ {w | ⟪w,e⟫ = 0} := by
        rintro _ ⟨z,rfl⟩
        exact he z
      exact closure_minimal ht
        (isClosed_eq (continuous_id.inner continuous_const) continuous_const) hx
    rw [ContinuousLinearMap.comp_apply, hu, map_zero]

section
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

theorem weak_adjoint (D : Z →ₗ[ℝ] H) (A : Z →ₗ[ℝ] Y)
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ z, ‖A z‖ ≤ C * ‖D z‖) :
    ∃ L : Y →L[ℝ] H, ‖L‖ ≤ C ∧ (∀ w z, ⟪D z, L w⟫ = ⟪A z, w⟫) ∧
      ∀ e, (∀ z, ⟪D z, e⟫ = 0) → ∀ w, ⟪e,L w⟫ = 0 := by
  obtain ⟨B, hb, e, he⟩ := hilbert_factor D A hc h
  refine ⟨B†, by rwa [LinearIsometryEquiv.norm_map], ?_, ?_⟩
  · intro w z
    rw [ContinuousLinearMap.adjoint_inner_right, e]
  · intro x h w
    rw [ContinuousLinearMap.adjoint_inner_right, he x h, inner_zero_left]

end
end Kahler
