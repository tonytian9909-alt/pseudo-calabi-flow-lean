module

public import Kahler.ShiftedEnergy

/-! # Cauchy–Schwarz for the zero-shift energy

Contractivity gives a positive semidefinite form even when the mass
map is isometric on a nonzero subspace. Its dual norm in the original
space is controlled by the energy seminorm with constant one.
-/

@[expose] public section
namespace Kahler

/-- Apply the semidefinite Cauchy–Schwarz inequality without installing
a competing norm instance on the domain. -/
theorem abs_bilin_le_sqrt_mul_sqrt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (symm : ∀ x y, B x y = B y x)
    (nonneg : ∀ x, 0 ≤ B x x) (u v : V) :
    |B u v| ≤ Real.sqrt (B u u) * Real.sqrt (B v v) := by
  let c : PreInnerProductSpace.Core ℝ V :=
    { inner := fun x y => B x y
      conj_inner_symm := fun x y => symm y x
      re_inner_nonneg := nonneg
      add_left := fun x y z => by rw [map_add]; rfl
      smul_left := fun x y r => by rw [map_smul]; rfl }
  exact InnerProductSpace.Core.norm_inner_le_norm (c := c) u v

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (j : V →L[ℝ] H) (contract : ‖j‖ ≤ 1)

theorem shiftedEnergy_zero_le_sq (u : V) : shiftedEnergy j 0 u u ≤ ‖u‖ ^ 2 := by
  rw [shiftedEnergy_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    zero_sub, neg_one_mul, ← sub_eq_add_neg]
  exact sub_le_self _ (sq_nonneg _)

include contract

theorem shiftedEnergy_zero_nonneg (u : V) : 0 ≤ shiftedEnergy j 0 u u := by
  simpa using shiftedEnergy_lower j contract 0 u

theorem shiftedEnergy_zero_cauchy (u v : V) :
    |shiftedEnergy j 0 u v| ≤
      Real.sqrt (shiftedEnergy j 0 u u) * Real.sqrt (shiftedEnergy j 0 v v) := by
  refine abs_bilin_le_sqrt_mul_sqrt _ ?_ (shiftedEnergy_zero_nonneg j contract) u v
  intro x y
  rw [shiftedEnergy_apply, shiftedEnergy_apply, real_inner_comm x y, real_inner_comm (j x) (j y)]

theorem shiftedEnergy_zero_norm_le (u : V) :
    ‖shiftedEnergy j 0 u‖ ≤ Real.sqrt (shiftedEnergy j 0 u u) := by
  refine (shiftedEnergy j 0 u).opNorm_le_bound (Real.sqrt_nonneg _) fun v => ?_
  apply (shiftedEnergy_zero_cauchy j contract u v).trans
  exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt (shiftedEnergy_zero_le_sq j v)).trans_eq
    (Real.sqrt_sq (norm_nonneg _))) (Real.sqrt_nonneg _)

end Kahler
