module

public import Kahler.Parabolic.ParabolicData
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Recovering a trace from positive-time regularity

A zero initial value and a forcing vanishing at the initial time permit
extension by zero on the left. This gives a uniform estimate before
solvability on the full interval is known. Multiplication by time squared
makes both compatibility conditions automatic.
-/
@[expose] public section
namespace Kahler.Parabolic
open Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι D : E →L[ℝ] F} {T : ℝ} {a : E} {f : ℝ → F} {u : ℝ → E}

private theorem zero_left {G : Type*} [Zero G] (p : ℝ → G) (h : p 0 = 0) {s r : ℝ}
    (hs : s ∈ Icc 0 r) : (if s < r then 0 else p (-r+s)) = 0 := by
  rcases hs.2.eq_or_lt with rfl | hlt
  · simp [h]
  exact ite_eq_left hlt

theorem Apriori.short (est : Apriori ι D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 ≤ T → T ≤ 1 → ∀ u f,
      Solves ι D T 0 f u → f 0 = 0 → ∀ B : ℝ, (∀ t ∈ Icc 0 T, ‖f t‖ ≤ B) →
      ∀ t ∈ Icc 0 T, ‖u t‖ ≤ C * B := by
  obtain ⟨C,hC,bound⟩ := est
  refine ⟨C,hC,?_⟩
  intro T hT small u f sol f₀ B hB t ht
  let r := 1 - T
  have hr : 0 ≤ r := sub_nonneg.mpr small
  have le : r ≤ 1 := sub_le_self _ hT
  have m : MapsTo (-r + ·) (Icc r 1) (Icc 0 T) := by
    intro s hs
    constructor <;> unfold r at * <;> linarith only [hs.1,hs.2]
  let v (s : ℝ) := if s < r then 0 else u (-r+s)
  let g (s : ℝ) := if s < r then 0 else f (-r+s)
  have ev : EqOn v 0 (Icc 0 r) := fun _ hs => zero_left u sol.initial hs
  have eg : EqOn g 0 (Icc 0 r) := fun _ hs => zero_left f f₀ hs
  have ev' : EqOn v (fun s => u (-r+s)) (Icc r 1) := fun _ hs => ite_eq_right hs.1.not_gt
  have eg' : EqOn g (fun s => f (-r+s)) (Icc r 1) := fun _ hs => ite_eq_right hs.1.not_gt
  have first : Solves ι D r 0 g v := Solves.zero.congr hr ev.symm eg.symm
  have main : Strong ι (fun _ => D) f u (Icc 0 T) := ⟨sol.cont,sol.deriv⟩
  have aux := (main.translate m).congr ev'.symm
  have tail : Strong ι (fun _ => D) g v (Icc r 1) := by
    refine ⟨aux.cont,fun s hs => ?_⟩
    rw [eg' hs]
    exact aux.deriv s hs
  have eq := Icc_union_Icc_eq_Icc hr le
  have both : Strong ι (fun _ => D) g v (Icc 0 1) := by
    rw [← eq]
    exact Strong.union ⟨first.cont,first.deriv⟩ tail isClosed_Icc isClosed_Icc
  have data : ContinuousOn g (Icc 0 1) := by
    rw [← eq]
    exact first.data.union_of_isClosed
      ((sol.data.comp (continuous_const.add continuous_id).continuousOn m).congr eg')
      isClosed_Icc isClosed_Icc
  have full : Solves ι D 1 0 g v := ⟨both.cont,first.initial,data,both.deriv⟩
  have hb (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : ‖g s‖ ≤ B := by
    rw [← eq] at hs
    rcases hs with h | h
    · rw [eg h,Pi.zero_apply,norm_zero]
      exact (norm_nonneg _).trans (hB t ht)
    rw [eg' h]
    exact hB _ (m h)
  have ht' : r+t ∈ Icc r 1 :=
    ⟨le_add_of_nonneg_right ht.1,by unfold r; linarith only [ht.2]⟩
  have e := bound _ _ full B hb (r+t) ⟨hr.trans ht'.1,ht'.2⟩
  simpa only [ev' ht',neg_add_cancel_left] using e

theorem Solves.square_time (sol : Solves ι D T a f u) :
    Solves ι D T 0 (fun s => (2*s) • ι (u s) + s^2 • f s) (fun s => s^2 • u s) := by
  have cp : ContinuousOn (fun t : ℝ => t^2) (Icc 0 T) := (continuous_id.pow 2).continuousOn
  refine ⟨cp.smul sol.cont,by simp,((continuous_const.mul continuous_id).continuousOn.smul
    (ι.continuous.comp_continuousOn sol.cont)).add (cp.smul sol.data),fun s hs => ?_⟩
  have d : HasDerivAt (fun x : ℝ => x^2) (2*s) s := by
    simpa using! (hasDerivAt_id' s).pow 2
  simp only [map_smul]
  convert d.hasDerivWithinAt.smul (sol.deriv s hs) using 1
  simp only [smul_add]
  abel


variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {S : F →L[ℝ] G} {B K A : ℝ}

/-- For a path with observed size at most `B*T` and bounded forcing,
the strong endpoint norm grows at most like `1/T`. No initial strong
bound enters the constant. -/
theorem Apriori.endpoint (est : Apriori ι D) (hk : 0 ≤ K)
    (interp : ∀ v, ‖ι v‖^2 ≤ K * (‖S (ι v)‖ * ‖v‖)) (hb : 0 ≤ B) (ha : 0 ≤ A) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ T : ℝ, 0 < T → T ≤ 1 → ∀ a u f,
      Solves ι D T a f u → (∀ s ∈ Icc 0 T, ‖S (ι (u s))‖ ≤ B*T) →
      (∀ s ∈ Icc 0 T, ‖f s‖ ≤ A) → T * ‖u T‖ ≤ L := by
  obtain ⟨C,hc,bound⟩ := est.short
  refine ⟨C * (2 * (A + 3*K*B*C) + A),by positivity,?_⟩
  intro T pos small a u f sol cu cf
  have ht := pos.le
  have cv : ContinuousOn (fun s => s * ‖ι (u s)‖) (Icc 0 T) :=
    continuousOn_id.mul (ι.continuous.comp_continuousOn sol.cont).norm
  obtain ⟨r,hr,top⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht) cv
  let M := r * ‖ι (u r)‖
  have cap (s : ℝ) (hs : s ∈ Icc 0 T) :
      s^2 * ‖u s‖ ≤ C * (2*M + T*A) := by
    rw [← Real.norm_of_nonneg (sq_nonneg s), ← norm_smul]
    refine bound T ht small _ _ sol.square_time (by simp) _ ?_ s hs
    intro x hx
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg (mul_nonneg zero_le_two hx.1), mul_assoc]
      exact mul_le_mul_of_nonneg_left (top hx) zero_le_two
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg x)]
    exact mul_le_mul ((pow_le_of_le_one hx.1 (hx.2.trans small) (by decide : 2 ≠ 0)).trans hx.2)
      (cf x hx) (norm_nonneg _) ht
  have aux : M^2 ≤ K * (B*T) * (C * (2*M + T*A)) := by
    calc
      _ ≤ r^2 * (K * (B*T * ‖u r‖)) := by
        unfold M
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left ((interp _).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (cu r hr) (norm_nonneg _)) hk))
          (sq_nonneg _)
      _ = K * (B*T) * (r^2 * ‖u r‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (cap r hr) (by positivity)
  have size : M ≤ (A + 3*K*B*C)*T := by
    by_cases h : M ≤ T*A
    · rw [mul_comm T] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) ht)
    have p := lt_of_le_of_lt (mul_nonneg ht ha) (lt_of_not_ge h)
    have big := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_of_not_ge h) hc) (mul_nonneg hk (mul_nonneg hb ht))
    apply le_of_mul_le_mul_right _ p
    linarith only [aux,big,mul_nonneg (mul_nonneg ha ht) p.le]
  have fin := (cap T (right_mem_Icc.mpr ht)).trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left size zero_le_two) (le_refl (T*A))) hc)
  apply le_of_mul_le_mul_left _ pos
  linarith only [fin]

end Kahler.Parabolic
