module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A shrinking metric parameter on expanding sets

For balls of radii R + 1 − (3/4)^i the squared inverse gap is at
most 16 · 2^i. Halving the metric parameter at every step absorbs
this loss. Only a global upper bound on the masses is needed.
-/
@[expose] public section
noncomputable section
namespace Kahler.NestedVolume
open Set

def radius (R : ℝ) (i : ℕ) : ℝ := R + 1 - (3/4 : ℝ)^i

@[simp] theorem start (R : ℝ) : radius R 0 = R := by simp [radius]

theorem inside (R : ℝ) (i : ℕ) : R ≤ radius R i ∧ radius R i < R + 1 := by
  have lo := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num) (n := i)
  exact ⟨by unfold radius; linarith,sub_lt_self _ (by positivity)⟩

theorem gap (R : ℝ) (i : ℕ) : radius R i < radius R (i+1) ∧
    1 ≤ (16 * (2:ℝ)^i) * (radius R (i+1) - radius R i)^2 := by
  have eq : radius R (i+1) - radius R i = (3/4:ℝ)^i / 4 := by
    unfold radius
    rw [pow_succ]
    ring
  refine ⟨sub_pos.mp (eq.trans_gt (by positivity)),?_⟩
  rw [eq,div_pow,← pow_mul,mul_comm i 2,pow_mul]
  have power := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2 * (3/4)^2) (n := i)
  rw [mul_pow] at power
  linarith only [power]

def time (C : ℝ) : ℝ := (2 * (1+C))⁻¹

theorem time_range {C : ℝ} (hc : 0 ≤ C) : 0 < time C ∧ time C ≤ 1/2 := by
  unfold time
  exact ⟨by positivity,by rw [inv_eq_one_div]; gcongr; linarith⟩

/-- The mass need not be monotone in either variable. -/
theorem bound (R : ℝ) {C V : ℝ} (hc : 0 ≤ C) (M : ℝ → ℝ → ℝ)
    (mass : ∀ t, 0 < t → t ≤ 1/2 → ∀ D, 0 ≤ M t D ∧ M t D ≤ 1)
    (step : ∀ i : ℕ, ∀ t, 0 < t → t ≤ 1/2 →
      M t (radius R i) ≤ V + t * (C * 2^i) * M (t/2) (radius R (i+1))) :
    M (time C) R ≤ 2 * V := by
  let t (i : ℕ) := time C / 2^i
  let m (i : ℕ) := M (t i) (radius R i)
  obtain ⟨ht,hi⟩ := time_range hc
  have pos (i) : 0 < t i := by unfold t; positivity
  have small (i) : t i ≤ 1/2 :=
    (div_le_self ht.le (one_le_pow₀ one_le_two)).trans hi
  have val (i) : 0 ≤ m i ∧ m i ≤ 1 := mass _ (pos i) (small i) _
  have bdd : BddAbove (range m) := ⟨1,forall_mem_range.mpr fun i => (val i).2⟩
  have est (i) : m i ≤ V + (1/2) * m (i+1) := by
    have eq : t (i+1) = t i / 2 := by unfold t; rw [pow_succ]; ring
    have fac : t i * (C * 2^i) ≤ 1/2 := by
      unfold t time
      rw [mul_comm C, ← mul_assoc,div_mul_cancel₀ _ (by positivity)]
      rw [inv_mul_le_iff₀ (by positivity)]
      linarith
    refine (step i _ (pos i) (small i)).trans (add_le_add le_rfl ?_)
    rw [← eq]
    exact mul_le_mul_of_nonneg_right fac (val _).1
  have sup : sSup (range m) ≤ V + 1/2 * sSup (range m) :=
    csSup_le (range_nonempty m) (forall_mem_range.mpr fun i =>
      (est i).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (le_csSup bdd (mem_range_self (i+1))) (by norm_num))))
  have m0 : m 0 ≤ 2 * V := (le_csSup bdd (mem_range_self 0)).trans (by linarith only [sup])
  simpa only [m,t,pow_zero,div_one,start] using m0

end Kahler.NestedVolume
