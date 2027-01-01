module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Algebra.Order.Module.Defs
import Mathlib.Algebra.Order.Module.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Positive resolvent powers at two scales

For T = (1 − tL)⁻¹ and S = (1 − sL)⁻¹ the two-scale identity suffices
to compare powers and split the sum t(T + ⋯ + Tᵐ) into positive blocks.
No kernel, spectral expansion, or bound on the generator is used.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A positive majorant of the shifted inverse for m ≥ 1. -/
def resolventSum (T : E →L[ℝ] E) (t : ℝ) (m : ℕ) (f : E) : E :=
  t • ∑ i ∈ range m, (T ^ (i + 1)) f

theorem resolventSum_succ (T : E →L[ℝ] E) (t : ℝ) (m : ℕ) (f : E) :
    resolventSum T t (m+1) f = resolventSum T t m f + t • (T ^ (m+1)) f := by
  rw [resolventSum, sum_range_succ, smul_add, resolventSum]

private theorem next_pow (A : E →L[ℝ] E) (m : ℕ) (x : E) :
    (A ^ (m+1)) x = (A ^ m) (A x) := by
  rw [pow_succ, mul_apply_eq_comp]

variable [PartialOrder E]

/-- Positivity is order preservation on functions. No Hilbert-space
operator order is required. -/
structure ResolventPair (T S : E →L[ℝ] E) (t s : ℝ) : Prop where
  ordered : PosSMulMono ℝ E
  pos : 0 < s
  le : s ≤ t
  mono : Monotone T
  mono' : Monotone S
  identity : ∀ f, t • T f - s • S f = (t-s) • T (S f)

namespace ResolventPair
variable {T S : E →L[ℝ] E} {t s : ℝ} {f : E} (h : ResolventPair T S t s)
include h

theorem pos_t : 0 < t := h.pos.trans_le h.le

theorem pow_mono (m : ℕ) : Monotone (T ^ m) := by
  simpa only [FunLike.coe_pow_eq_iterate] using h.mono.iterate m

theorem pow_nonneg (m : ℕ) (hf : 0 ≤ f) : 0 ≤ (T ^ m) f :=
  (map_zero _).symm.trans_le (h.pow_mono m hf)

theorem pow_nonneg' (m : ℕ) (hf : 0 ≤ f) : 0 ≤ (S ^ m) f := by
  have mono : Monotone (S ^ m) := by
    simpa only [FunLike.coe_pow_eq_iterate] using h.mono'.iterate m
  exact (map_zero _).symm.trans_le (mono hf)

private theorem sum_step (m : ℕ) (f : E) :
    resolventSum T t (m+1) f =
      s • S f + resolventSum T t m (S f) + (t-s) • (T ^ (m+1)) (S f) := by
  induction m with
  | zero =>
    simpa [resolventSum, add_comm] using sub_eq_iff_eq_add.mp (h.identity f)
  | succ m ih =>
    have e := congrArg (T ^ (m+1)) (h.identity f)
    simp only [map_sub, map_smul, ← next_pow] at e
    rw [resolventSum_succ, ih, resolventSum_succ, sub_eq_iff_eq_add.mp e]
    module

/-- Every term in a block has exactly m+1 factors, also for m = 1. -/
theorem sum_sub (m : ℕ) (f : E) :
    resolventSum T t m f - resolventSum S s m f =
      (t-s) • ∑ i ∈ range m, (T ^ (i+1)) ((S ^ (m-i)) f) := by
  induction m generalizing f with
  | zero => simp [resolventSum]
  | succ m ih =>
    have e : resolventSum S s (m+1) f = resolventSum S s m (S f) + s • S f := by
      simp only [resolventSum, sum_range_succ' _ m, smul_add, zero_add, pow_one]
      congr 2
    rw [h.sum_step, e, sum_range_succ, Nat.add_sub_cancel_left, pow_one, smul_add]
    have eq : (∑ i ∈ range m, (T ^ (i+1)) ((S ^ (m+1-i)) f)) =
        ∑ i ∈ range m, (T ^ (i+1)) ((S ^ (m-i)) (S f)) := by
      refine sum_congr rfl fun i hi => ?_
      rw [Nat.succ_sub (mem_range.mp hi).le, next_pow S]
    rw [eq, ← ih]
    abel

variable [IsOrderedAddMonoid E]

theorem scaled_le (hf : 0 ≤ f) : (s/t) • S f ≤ T f := by
  let := h.ordered
  have nn : 0 ≤ T (S f) := by
    simpa using h.pow_nonneg 1 (by simpa using h.pow_nonneg' 1 hf : 0 ≤ S f)
  have le := sub_nonneg.mp ((h.identity f).symm ▸
    smul_nonneg (sub_nonneg.mpr h.le) nn : 0 ≤ t • T f - s • S f)
  rw [div_eq_inv_mul, mul_smul]
  exact (smul_le_smul_of_nonneg_left le (inv_pos.mpr h.pos_t).le).trans_eq
    (inv_smul_smul₀ h.pos_t.ne' _)

theorem le_scaled (hf : 0 ≤ f) : S f ≤ (t/s) • T f := by
  let := h.ordered
  have le := smul_le_smul_of_nonneg_left (h.scaled_le hf) (inv_pos.mpr
    (div_pos h.pos h.pos_t)).le
  rwa [inv_smul_smul₀ (div_pos h.pos h.pos_t).ne', inv_div] at le

/-- In one step the loss is bounded by a single extra power of T
provided the two times differ by a factor of at most two. -/
theorem one_step (hnear : t ≤ 2*s) (hf : 0 ≤ f) :
    T f ≤ (s/t) • S f + T (T f) := by
  let := h.ordered
  have nn : 0 ≤ T (S f) := by
    simpa using h.pow_nonneg 1 (by simpa using h.pow_nonneg' 1 hf : 0 ≤ S f)
  have e : T f - (s/t) • S f = ((t-s)/t) • T (S f) := by
    rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← h.identity,
      smul_sub, inv_smul_smul₀ h.pos_t.ne']
  apply sub_le_iff_le_add'.mp
  rw [e]
  have le := div_le_div_of_nonneg_right (show t-s ≤ s by linarith) h.pos_t.le
  have sub := sub_nonneg.mpr le
  have bound := sub_nonneg.mp (show 0 ≤ (s/t) • T (S f) - ((t-s)/t) • T (S f) by
    rw [← sub_smul]
    exact smul_nonneg sub nn)
  refine bound.trans ?_
  rw [← map_smul]
  exact h.mono (h.scaled_le hf)

theorem power_le (hnear : t ≤ 2*s) (m : ℕ) (hf : 0 ≤ f) :
    (T ^ m) f ≤ ((s/t)^m) • ((S ^ m) f) + (m:ℝ) • ((T ^ (m+1)) f) := by
  let := h.ordered
  have hp := (div_pos h.pos h.pos_t).le
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    have nh : 0 ≤ S f := by simpa using h.pow_nonneg' 1 hf
    have a := h.pow_mono m (h.one_step hnear hf)
    simp only [map_add, map_smul, ← next_pow] at a
    have b := smul_le_smul_of_nonneg_left (ih nh) hp
    rw [smul_add, ← mul_smul, ← pow_succ', ← next_pow S,
      smul_comm (s/t) (m:ℝ), ← map_smul (T ^ (m+1))] at b
    have c := smul_le_smul_of_nonneg_left (h.pow_mono (m+1) (h.scaled_le hf))
      (Nat.cast_nonneg (α := ℝ) m)
    rw [← next_pow] at c
    refine a.trans ((add_le_add_left (b.trans (add_le_add_right c _)) _).trans_eq ?_)
    rw [Nat.cast_succ, add_smul, one_smul, add_assoc]

theorem half_power_le (he : s = t/2) (m : ℕ) (hf : 0 ≤ f) :
    (T ^ m) f ≤ ((1/2:ℝ)^m) • ((S ^ m) f) + (m:ℝ) • ((T ^ (m+1)) f) := by
  have e : s/t = 1/2 := by rw [div_eq_iff h.pos_t.ne', he]; ring
  simpa only [e] using h.power_le (by linarith) m hf

theorem le_scaled_pow (m : ℕ) (hf : 0 ≤ f) :
    (S ^ m) f ≤ ((t/s)^m) • ((T ^ m) f) := by
  let := h.ordered
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ' S, mul_apply_eq_comp, pow_succ' T, mul_apply_eq_comp]
    have step := smul_le_smul_of_nonneg_left (h.mono ih) (div_pos h.pos_t h.pos).le
    rw [map_smul, ← mul_smul, ← pow_succ'] at step
    exact (h.le_scaled (h.pow_nonneg' m hf)).trans step

/-- A positive source can be estimated using the whole sum. -/
theorem majorizes {m : ℕ} (hm : 0 < m) (hf : 0 ≤ f) :
    t • T f ≤ resolventSum T t m f := by
  let := h.ordered
  apply smul_le_smul_of_nonneg_left _ h.pos_t.le
  simpa only [zero_add, pow_one] using
    (single_le_sum (f := fun i : ℕ => (T ^ (i+1)) f)
      (fun i _ => h.pow_nonneg (i+1) hf) (mem_range.mpr hm))

theorem sum_sub_nonneg (m : ℕ) (hf : 0 ≤ f) :
    0 ≤ resolventSum T t m f - resolventSum S s m f := by
  let := h.ordered
  rw [h.sum_sub]
  exact smul_nonneg (sub_nonneg.mpr h.le)
    (sum_nonneg fun i _ => h.pow_nonneg _ (h.pow_nonneg' _ hf))

theorem sum_sub_le (m : ℕ) (hf : 0 ≤ f) :
    resolventSum T t m f - resolventSum S s m f ≤
      (t-s) • (((m:ℝ)*(t/s)^m) • ((T ^ (m+1)) f)) := by
  let := h.ordered
  rw [h.sum_sub]
  apply smul_le_smul_of_nonneg_left _ (sub_nonneg.mpr h.le)
  have le : 1 ≤ t/s := (one_le_div h.pos).mpr h.le
  have eq : (∑ _i ∈ range m, (t/s)^m • ((T ^ (m+1)) f)) =
      ((m:ℝ)*(t/s)^m) • ((T ^ (m+1)) f) := by
    rw [sum_const, card_range, mul_smul, Nat.cast_smul_eq_nsmul]
  refine le_trans (sum_le_sum fun i hi => ?_) eq.le
  have step := h.pow_mono (i+1) (h.le_scaled_pow (m-i) hf)
  have e : i + 1 + (m-i) = m+1 := by have := mem_range.mp hi; omega
  rw [map_smul, ← mul_apply_eq_comp _ (T ^ (m-i)), ← pow_add, e] at step
  refine step.trans (sub_nonneg.mp ?_)
  rw [← sub_smul]
  exact smul_nonneg (sub_nonneg.mpr (pow_le_pow_right₀ le (Nat.sub_le m i))) (h.pow_nonneg _ hf)

end ResolventPair
end Kahler
