module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Stampacchia iteration for a decreasing distribution function

In Tian–Zheng (4.8), increasing the level by 2M m(k)^θ cuts the
remaining mass by a factor of four. The quantity k + K m(k)^θ
then decreases, so every level stays below the same finite endpoint.
No continuity of m or underlying measure is required.
-/
@[expose] public section
noncomputable section
namespace Kahler

/-- When M = 0 the recurrence controls every positive level but allows
a jump at zero. A positive constant in that case is essential. -/
def stampacchiaConstant (M θ : ℝ) : ℝ :=
  if M = 0 then 1 else 2 * M / (1 - (1 / 4 : ℝ) ^ θ)

private theorem quarter_gap {θ : ℝ} (ht : 0 < θ) : 0 < 1 - (1 / 4 : ℝ) ^ θ :=
  sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) ht)

theorem stampacchiaConstant_nonneg {M θ : ℝ} (hm : 0 ≤ M) (ht : 0 < θ) :
    0 ≤ stampacchiaConstant M θ := by
  unfold stampacchiaConstant
  split
  · exact zero_le_one
  · exact div_nonneg (mul_nonneg zero_le_two hm) (quarter_gap ht).le

/-- The iteration bound for a quadratic level-set recurrence with an
arbitrary positive gain in the exponent. -/
theorem stampacchia {m : ℝ → ℝ} {M θ : ℝ} (hm : 0 ≤ M) (ht : 0 < θ)
    (pos : ∀ k, 0 ≤ k → 0 ≤ m k) (anti : AntitoneOn m (Set.Ici 0))
    (step : ∀ k l, 0 ≤ k → k < l → (l - k)^2 * m l ≤ (M * (m k)^θ)^2 * m k) :
    m (stampacchiaConstant M θ * (m 0)^θ) = 0 := by
  let K := stampacchiaConstant M θ
  let L := K * (m 0)^θ
  have hk : 0 ≤ K := stampacchiaConstant_nonneg hm ht
  have hl : 0 ≤ L := mul_nonneg hk (Real.rpow_nonneg (pos 0 le_rfl) _)
  refine le_antisymm ?_ (pos L hl)
  by_contra! nonzero
  change 0 < m L at nonzero
  have initial : 0 < m 0 := nonzero.trans_le (anti le_rfl hl hl)
  rcases hm.eq_or_lt with zero | positive
  · have hL : 0 < L := by
      unfold L K stampacchiaConstant
      rw [ite_eq_left zero.symm, one_mul]
      exact Real.rpow_pos_of_pos initial _
    have h := step 0 L le_rfl hL
    rw [← zero, zero_mul, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero] at h
    exact (mul_pos (pow_pos hL _) nonzero).not_ge h
  have balance : K * (1 - (1 / 4 : ℝ)^θ) = 2 * M := by
    unfold K stampacchiaConstant
    rw [ite_eq_right positive.ne', div_mul_cancel₀ _ (quarter_gap ht).ne']
  have below {k : ℝ} (h : 0 ≤ k) (e : k + K * (m k)^θ ≤ L) : k ≤ L :=
    (le_add_of_nonneg_right (mul_nonneg hk (Real.rpow_nonneg (pos k h) _))).trans e
  have levels : ∀ j : ℕ, ∃ k, 0 ≤ k ∧ k + K * (m k)^θ ≤ L ∧ m k ≤ (1 / 4 : ℝ)^j * m 0 := by
    intro j
    induction j with
    | zero => exact ⟨0,le_rfl,by rw [zero_add],by simp⟩
    | succ j ih =>
      obtain ⟨k,h,e,mass⟩ := ih
      have mk : 0 < m k := nonzero.trans_le (anti h hl (below h e))
      let l := k + 2 * M * (m k)^θ
      have rise : k < l :=
        lt_add_of_pos_right _ (mul_pos (mul_pos zero_lt_two positive) (Real.rpow_pos_of_pos mk _))
      have drop : m l ≤ 1 / 4 * m k := by
        apply le_of_mul_le_mul_left _ (pow_pos (sub_pos.mpr rise) 2)
        refine (step k l h rise).trans_eq ?_
        unfold l
        ring
      have hl' := h.trans rise.le
      refine ⟨l,hl',?_,?_⟩
      · have decay := Real.rpow_le_rpow (pos l hl') drop ht.le
        rw [Real.mul_rpow (by norm_num) mk.le] at decay
        calc
          _ ≤ l + K * ((1 / 4 : ℝ)^θ * (m k)^θ) :=
            add_le_add_right (mul_le_mul_of_nonneg_left decay hk) _
          _ = k + K * (m k)^θ := by
            unfold l
            rw [← balance]
            ring
          _ ≤ L := e
      · rw [pow_succ', mul_assoc]
        exact drop.trans (mul_le_mul_of_nonneg_left mass (by norm_num))
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (div_pos nonzero initial) (by norm_num : (1/4:ℝ) < 1)
  obtain ⟨k,h,e,mass⟩ := levels j
  exact ((lt_div_iff₀ initial).mp hj).not_ge ((anti h hl (below h e)).trans mass)

end Kahler
