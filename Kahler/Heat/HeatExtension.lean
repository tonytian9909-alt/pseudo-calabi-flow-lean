module

public import Kahler.Heat.HeatCoordinates
public import Kahler.Parabolic.FrozenCauchy
import Mathlib.Tactic.Linarith

/-! # From unit-time heat estimates to finite intervals

Patching gives existence independently of the estimates. For the latter,
carry the forcing bound along with the solution norm. Each unit step then
costs a single factor `C + 1`, including for the integrated forcing term.
-/
@[expose] public section
namespace Kahler.Parabolic.Heat
open Set Filter

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ι D : E →L[ℝ] F}
  {C B T t s : ℝ} {a : E} {f : ℝ → F} {u q : ℝ → E}

theorem wellPosed (h : Heat ι D 1 C) (ht : 0 ≤ T) :
    WellPosed ι (fun _ => D) 0 T := by
  apply WellPosed.of_short zero_lt_one ht
  intro t pos small a f hf
  obtain ⟨u,hu⟩ := h.solve _ pos small a f hf
  exact ⟨u, hu.initial, ⟨hu.cont,hu.deriv⟩, fun _ hv v =>
    h.unique pos small hu ⟨v.cont,hv,hf,v.deriv⟩⟩

private theorem step (h : Heat ι D 1 C) (sol : Solves ι D T a f u)
    (hq : ContinuousOn q (Icc 0 T)) (ht : t ≤ T) (hs : 0 ≤ s) (st : s ≤ t)
    (small : t - s ≤ 1) (hb : ∀ x ∈ Icc 0 t, ‖f x - ι (q x)‖ ≤ B) :
    ‖u t‖ + B ≤ (C + 1) * (‖u s‖ + B + ∫ x in s..t, ‖q x‖) := by
  have bp := (norm_nonneg _).trans (hb s ⟨hs,st⟩)
  rcases st.eq_or_lt with rfl | st
  · rw [intervalIntegral.integral_same, add_zero]
    exact le_mul_of_one_le_left (add_nonneg (norm_nonneg _) bp)
      (le_add_of_nonneg_left h.pos.le)
  have m : MapsTo (s + ·) (Icc 0 (t-s)) (Icc 0 t) := by
    intro x hx
    exact ⟨add_nonneg hs hx.1, by linarith only [hx.2]⟩
  have n := m.mono_right (Icc_subset_Icc_right ht)
  have d : Strong ι (fun _ => D) f u (Icc 0 T) := ⟨sol.cont,sol.deriv⟩
  have shifted := d.translate n
  have sl : Solves ι D (t-s) (u s) (fun x => f (s+x)) (fun x => u (s+x)) :=
    ⟨shifted.cont, by simp, sol.data.comp (continuous_const.add continuous_id).continuousOn n,
      shifted.deriv⟩
  have bound := h.split (sub_pos.mpr st) small sl (q := fun x => q (s+x))
    (hq.comp (continuous_const.add continuous_id).continuousOn n)
    (right_mem_Icc.mpr (sub_nonneg.mpr st.le)) (fun _ hx => hb _ (m hx))
  rw [intervalIntegral.integral_comp_add_left (fun x => ‖q x‖) s, add_zero,
    add_sub_cancel, ← mul_add] at bound
  rw [add_mul, one_mul]
  exact add_le_add bound ((le_add_of_nonneg_left (norm_nonneg _)).trans
    (le_add_of_nonneg_right (intervalIntegral.integral_nonneg_of_forall st.le
      (fun x => norm_nonneg (q x)))))

/-- Both parts of the forcing are estimated on the elapsed interval only. -/
theorem split_steps (h : Heat ι D 1 C) (sol : Solves ι D T a f u)
    (hq : ContinuousOn q (Icc 0 T)) (n : ℕ) (ht : t ∈ Icc 0 T) (hn : t ≤ n)
    (hb : ∀ x ∈ Icc 0 t, ‖f x - ι (q x)‖ ≤ B) :
    ‖u t‖ + B ≤ (C+1)^n * (‖a‖ + B + ∫ x in (0:ℝ)..t, ‖q x‖) := by
  induction n generalizing t with
  | zero =>
    rw [Nat.cast_zero] at hn
    simp [hn.antisymm ht.1, sol.initial]
  | succ n ih =>
    let s := min t (n : ℝ)
    have hs : 0 ≤ s := le_min ht.1 (Nat.cast_nonneg _)
    have st : s ≤ t := min_le_left _ _
    have small : t - s ≤ 1 := by
      rw [Nat.cast_succ] at hn
      exact sub_le_comm.mp (le_min (sub_le_self _ zero_le_one) (by linarith only [hn]))
    have prev := ih ⟨hs,st.trans ht.2⟩ (min_le_right _ _)
      (fun x hx => hb x (Icc_subset_Icc_right st hx))
    have adj := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      ((hq.norm.mono (Icc_subset_Icc_right (st.trans ht.2))).intervalIntegrable_of_Icc hs)
      ((hq.norm.mono (Icc_subset_Icc hs ht.2)).intervalIntegrable_of_Icc st)
    have ip : 0 ≤ ∫ x in s..t, ‖q x‖ :=
      intervalIntegral.integral_nonneg_of_forall st (fun x => norm_nonneg (q x))
    refine (h.step sol hq ht.2 hs st small hb).trans ?_
    rw [pow_succ', mul_assoc, ← adj, ← add_assoc, mul_add ((C+1)^n)]
    have hc : 1 ≤ C + 1 := le_add_of_nonneg_left h.pos.le
    exact mul_le_mul_of_nonneg_left
      (add_le_add prev (le_mul_of_one_le_left ip (one_le_pow₀ hc))) (zero_le_one.trans hc)

theorem extend_explicit (h : Heat ι D 1 C) (T : ℝ) :
    Heat ι D T ((C+1)^⌈T⌉₊) where
  pos := pow_pos (add_pos h.pos zero_lt_one) _
  solve _ ht _ a f hf := by
    obtain ⟨u,ua,hu,_⟩ := h.wellPosed ht.le a f hf
    exact ⟨u,hu.cont,ua,hf,hu.deriv⟩
  schauder _ _ hl _ _ _ sol t ht B hb := by
    have bp := (norm_nonneg _).trans (hb _ (right_mem_Icc.mpr ht.1))
    have est := h.split_steps sol (q := 0) continuousOn_const ⌈T⌉₊ ht
      (ht.2.trans (hl.trans (Nat.le_ceil _))) (B := B) (by simpa using hb)
    exact (le_add_of_nonneg_right bp).trans (by simpa using est)
  duhamel _ _ hl _ hq _ sol t ht := by
    simpa using h.split_steps sol hq ⌈T⌉₊ ht
      (ht.2.trans (hl.trans (Nat.le_ceil _))) (B := 0) (by simp)

theorem extend (h : Heat ι D 1 C) (T : ℝ) (_ht : 0 < T) : ∃ K, Heat ι D T K :=
  ⟨_, h.extend_explicit T⟩

end Kahler.Parabolic.Heat
