module

public import Kahler.CompactInterpolation
public import Kahler.Heat.HeatCutoff
public import Kahler.Parabolic.ParabolicTensors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Density from positive-time heat paths

Shift the orbit to a strictly positive time before using it as a
homogeneous solution. An O(t) observed error and the O(1/t) endpoint
estimate place the difference in a fixed compact subset of F.
-/
@[expose] public section
namespace Kahler.Parabolic
open Set Function

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {ι D : E →L[ℝ] F} {S : F →L[ℝ] G}
  {v : ℝ → E}

theorem shift_homogeneous (cv : ContinuousOn v (Ioi 0))
    (deriv : ∀ t, 0 < t → HasDerivAt (fun s => ι (v s)) (D (v t)) t)
    {t : ℝ} (ht : 0 < t) (T : ℝ) :
    Solves ι D T (v t) 0 (fun s => v (t+s)) := by
  have m : MapsTo (t + ·) (Icc 0 T) (Ioi 0) := fun _ hx => add_pos_of_pos_of_nonneg ht hx.1
  refine ⟨cv.comp (continuous_const.add continuous_id).continuousOn m,by simp,
    continuousOn_const,fun s hs => ?_⟩
  simpa only [Pi.zero_apply,add_zero,one_smul] using!
    ((deriv _ (m hs)).scomp s ((hasDerivAt_id' s).const_add t)).hasDerivWithinAt

theorem subtract_datum {T : ℝ} {x : E} (h : Solves ι D T x 0 v) (a : E) :
    Solves ι D T (x-a) (fun _ => D a) (fun t => v t - a) := by
  refine ⟨h.cont.sub continuousOn_const,by simp [h.initial],continuousOn_const,fun s hs => ?_⟩
  simp only [map_sub,sub_add_cancel]
  simpa only [Pi.zero_apply,add_zero] using! (h.deriv s hs).sub_const (ι a)

theorem Apriori.trace (est : Apriori ι D)
    (compact : CompactInterpolation ι S) (inj : Injective S)
    {a : E} (cv : ContinuousOn v (Ioi 0))
    (d : ∀ t, 0 < t → HasDerivAt (fun s => ι (v s)) (D (v t)) t)
    {B : ℝ} (hb : 0 ≤ B) (err : ∀ t, 0 < t → ‖S (ι (v t - a))‖ ≤ B*t) :
    ι a ∈ closure {b : F | ∃ z : E, ι z = b ∧ ∃ w, Solves ι D 1 z 0 w} := by
  obtain ⟨K,hk,interp⟩ := compact.sq_bound inj
  obtain ⟨L,_,bound⟩ := est.endpoint hk interp (show 0 ≤ 2*B by positivity) (norm_nonneg (D a))
  apply compact.mem_closure inj (B := 2*B*L)
  intro ε he
  obtain ⟨t,hp,lt⟩ := exists_between (show 0 < min 1 (ε/(2*B+1)) by positivity)
  have h := lt_min_iff.mp lt
  have cap (s : ℝ) (hs : s ∈ Icc 0 t) : ‖S (ι (v (t+s) - a))‖ ≤ 2*B*t := by
    refine (err _ (add_pos_of_pos_of_nonneg hp hs.1)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hs.2 hb]
  have size := bound t hp h.1.le _ _ _
    (subtract_datum (shift_homogeneous cv d hp t) a) cap (fun _ _ => le_rfl)
  have e := cap t (right_mem_Icc.mpr hp.le)
  refine ⟨v (t+t) - a,?_,e.trans_lt ?_,?_⟩
  · rw [map_sub,sub_add_cancel]
    exact ⟨_,rfl,_,shift_homogeneous cv d (add_pos hp hp) 1⟩
  · linarith only [(lt_div_iff₀ (by positivity : 0 < 2*B+1)).mp h.2,hp]
  refine (mul_le_mul_of_nonneg_right e (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left size (by positivity)


theorem Apriori.denseForcing [CompleteSpace E] [CompleteSpace F] (est : Apriori ι D)
    (compact : CompactInterpolation ι S) (inj : Injective S)
    (hd : Dense {b : F | ∃ z : E, ι z = b ∧ ∃ v : ℝ → E, ContinuousOn v (Ioi 0) ∧
      (∀ t, 0 < t → HasDerivAt (fun s => ι (v s)) (D (v t)) t) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t, 0 < t → ‖S (ι (v t - z))‖ ≤ B * t}) :
    DenseForcing ι D := by
  apply denseForcing_of_homogeneous
  intro x
  refine closure_minimal ?_ isClosed_closure (hd x)
  rintro _ ⟨z,rfl,v,cv,d,B,hb,err⟩
  exact est.trace compact inj cv d hb err

end Kahler.Parabolic
