module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith

/-! # Preserving exponential decay under regularization

In Tian–Zheng (3.50)–(3.53) the common normalizing integral cancels.
Only an upper bound for d − V on the compact set is needed to choose
the regularization parameter. The resulting decay constant is C + 1.
-/
@[expose] public section
noncomputable section
namespace Kahler

variable {X : Type*}

def peakWeight (h : X → ℂ) (V : X → ℝ) (p ε : ℝ) (x : X) :=
  (‖h x‖ ^ 2 + ε) ^ p * Real.exp (-V x)

/-- The two sides of (3.51) hold even at zeros of h. -/
theorem peakWeight_increment (h : X → ℂ) (V : X → ℝ) {p ε : ℝ}
    (hp : 0 ≤ p) (hi : p ≤ 1) (he : 0 ≤ ε) (x : X) :
    peakWeight h V p 0 x ≤ peakWeight h V p ε x ∧
      peakWeight h V p ε x ≤ peakWeight h V p 0 x + ε ^ p * Real.exp (-V x) := by
  unfold peakWeight
  rw [add_zero, ← add_mul]
  have nn := sq_nonneg ‖h x‖
  have pos := (Real.exp_pos (-V x)).le
  exact ⟨mul_le_mul_of_nonneg_right (Real.rpow_le_rpow nn (le_add_of_nonneg_right he) hp) pos,
    mul_le_mul_of_nonneg_right (Real.rpow_add_le_add_rpow nn he hp hi) pos⟩

theorem regularize_peak [TopologicalSpace X] {S : Set X} {q : X} {d V : X → ℝ}
    {h : X → ℂ} {p C : ℝ} (hs : IsCompact S) (hd : ContinuousOn d S)
    (hv : ContinuousOn V S) (hq : h q = 1) (hp : 0 < p) (hi : p ≤ 1) (hc : 0 ≤ C)
    (decay : ∀ x ∈ S, peakWeight h V p 0 x ≤ C * Real.exp (-d x) * peakWeight h V p 0 q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ S, peakWeight h V p ε x ≤
      (C + 1) * Real.exp (-d x) * peakWeight h V p ε q := by
  obtain ⟨B, cap⟩ := hs.bddAbove_image (hd.sub hv)
  let ε := Real.exp (-V q - B) ^ p⁻¹
  have he : 0 < ε := Real.rpow_pos_of_pos (Real.exp_pos _) _
  have inc := peakWeight_increment h V hp.le hi he.le
  refine ⟨ε, he, fun x hx => ?_⟩
  have error : ε ^ p * Real.exp (-V x) ≤ Real.exp (-d x) * peakWeight h V p 0 q := by
    have bound : d x - V x ≤ B := cap ⟨x, hx, rfl⟩
    rw [show ε ^ p = Real.exp (-V q - B) from
      Real.rpow_inv_rpow (Real.exp_pos _).le hp.ne', peakWeight, hq, norm_one, one_pow,
      add_zero, Real.one_rpow, one_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith only [bound]
  refine ((inc x).2.trans (add_le_add (decay x hx) error)).trans ?_
  rw [← add_mul, ← add_one_mul]
  exact mul_le_mul_of_nonneg_left (inc q).1
    (mul_nonneg (add_nonneg hc zero_le_one) (Real.exp_pos _).le)

end Kahler
