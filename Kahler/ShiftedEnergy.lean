module

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-! # Resolving a shifted energy by Lax–Milgram

The norm of the form domain includes the mass term with coefficient one.
The map into the mass space need only be contractive. Replacing the
coefficient by a positive number gives coercivity even for shifts below one.
-/

@[expose] public section
noncomputable section
namespace Kahler
open scoped RealInnerProductSpace
open InnerProductSpace

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def shiftedEnergy (j : V →L[ℝ] H) (c : ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  innerSL ℝ + (c - 1) • (innerSL ℝ).bilinearComp j j

theorem shiftedEnergy_apply (j : V →L[ℝ] H) (c : ℝ) (x y : V) :
    shiftedEnergy j c x y = ⟪x, y⟫ + (c - 1) * ⟪j x, j y⟫ := rfl

theorem shiftedEnergy_lower (j : V →L[ℝ] H) (contract : ‖j‖ ≤ 1) (c : ℝ) (v : V) :
    min 1 c * ‖v‖ * ‖v‖ ≤ shiftedEnergy j c v v := by
  rw [shiftedEnergy_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    mul_assoc, ← sq]
  rcases le_total 1 c with h | h
  · rw [min_eq_left h, one_mul]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h) (sq_nonneg _))
  · rw [min_eq_right h]
    have le := j.le_of_opNorm_le contract v
    rw [one_mul] at le
    calc
      c * ‖v‖ ^ 2 = ‖v‖ ^ 2 + (c - 1) * ‖v‖ ^ 2 := by
        rw [sub_mul, one_mul, add_comm, sub_add_cancel]
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonpos_left
        (pow_le_pow_left₀ (norm_nonneg _) le 2) (sub_nonpos.mpr h)) _

theorem shiftedEnergy_coercive (j : V →L[ℝ] H) (contract : ‖j‖ ≤ 1) {c : ℝ} (hc : 0 < c) :
    IsCoercive (shiftedEnergy j c) :=
  ⟨min 1 c, lt_min zero_lt_one hc, shiftedEnergy_lower j contract c⟩

/-- The explicit lower bound controls the norm of any weak solution. -/
theorem shiftedEnergy_bound (j : V →L[ℝ] H) (contract : ‖j‖ ≤ 1) {c : ℝ}
    {F : V →L[ℝ] ℝ} {u : V} (sol : ∀ v, shiftedEnergy j c u v = F v) :
    min 1 c * ‖u‖ ≤ ‖F‖ := by
  rcases (norm_nonneg u).eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact norm_nonneg _
  apply (mul_le_mul_iff_left₀ h).mp
  refine (shiftedEnergy_lower j contract c u).trans ?_
  rw [sol]
  exact (le_abs_self _).trans (F.le_opNorm u)

theorem existsUnique_shiftedEnergy [CompleteSpace V] (j : V →L[ℝ] H)
    (contract : ‖j‖ ≤ 1) {c : ℝ} (hc : 0 < c) (F : V →L[ℝ] ℝ) :
    ∃! u : V, ∀ v : V, shiftedEnergy j c u v = F v := by
  have h := shiftedEnergy_coercive j contract hc
  let T := h.continuousLinearEquivOfBilin
  let y := (toDual ℝ V).symm F
  have repr (v : V) : ⟪y, v⟫ = F v := toDual_symm_apply
  refine ⟨T.symm y, fun v => ?_, fun u hu => ?_⟩
  · rw [← h.continuousLinearEquivOfBilin_apply]
    change ⟪T (T.symm y), v⟫ = _
    rw [T.apply_symm_apply, repr]
  · apply T.injective
    rw [T.apply_symm_apply]
    exact (h.unique_continuousLinearEquivOfBilin fun v => (repr v).trans (hu v).symm).symm

end Kahler
