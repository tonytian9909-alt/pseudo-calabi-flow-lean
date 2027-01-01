module

public import Kahler.HalfSup
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Choosing a scale and a point for consecutive resolvent powers

A small contribution from the preceding power at half the scale can
be absorbed at an approximate maximum. The index may range over all
positive scales, with no compactness assumption at zero.
-/
@[expose] public section
namespace Kahler

theorem exists_absorbing_power (D : ℝ) :
    ∃ m : ℕ, 0 < m ∧ (1/2 : ℝ)^m * D ≤ 1/4 := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (max (4*D) 1) (by norm_num : (1:ℝ) < 2)
  refine ⟨m,Nat.pos_of_ne_zero (fun e => ?_),?_⟩
  · rw [e,pow_zero] at hm
    exact hm.not_ge (le_max_right _ _)
  · rw [one_div, inv_pow, inv_mul_le_iff₀ (by positivity)]
    linarith only [(le_max_left _ _).trans hm.le]

/-- If the lower iterate U is dominated by a small dyadic error
and a multiple of the next iterate W, then a single value of WV
controls both iterates at all indices. -/
theorem exists_dominating_step {I : Type*} {U W V : I → ℝ} (down : I → I)
    {m : ℕ} {D : ℝ} (absorb : (1/2 : ℝ)^m * D ≤ 1/4)
    (hu : ∀ i, 0 ≤ U i) (hw : ∀ i, 0 ≤ W i) (hv : ∀ i, 0 < V i)
    (bdd : BddAbove (Set.range fun i => (U i + W i) * V i))
    (volume : ∀ i, V i ≤ D * V (down i))
    (step : ∀ i, U i ≤ (1/2 : ℝ)^m * U (down i) + m * W i)
    {z : I} (hz : 0 < W z) :
    ∃ i, 0 < W i ∧ ∀ j, (U j + W j) * V j ≤ 4 * (m + 1 : ℝ) * (W i * V i) := by
  obtain ⟨i,hi,dom⟩ := exists_half_sup _ bdd
    (mul_pos (add_pos_of_nonneg_of_pos (hu z) hz) (hv z))
  have err : (1/2 : ℝ)^m * U (down i) * V i ≤ (U i + W i) * V i / 2 := by
    have nu := hu (down i)
    have nw := hw (down i)
    have nv := hv (down i)
    calc
      _ ≤ (1/2 : ℝ)^m * (U (down i) + W (down i)) * (D * V (down i)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right nw) (by positivity))
          (volume i) (hv i).le (by positivity)
      _ = ((1/2 : ℝ)^m * D) * ((U (down i) + W (down i)) * V (down i)) := by ring
      _ ≤ 1/4 * (2 * ((U i + W i) * V i)) :=
        mul_le_mul absorb (dom (down i)) (by positivity) (by norm_num)
      _ = _ := by ring
  have saved : 2 * ((U i + W i) * V i) ≤ 4 * (m + 1 : ℝ) * (W i * V i) := by
    linarith only [err,mul_le_mul_of_nonneg_right (step i) (hv i).le]
  have hp := pos_of_mul_pos_right ((mul_pos zero_lt_two hi).trans_le saved) (by positivity)
  exact ⟨i,pos_of_mul_pos_left hp (hv i).le,fun j => (dom j).trans saved⟩

end Kahler
