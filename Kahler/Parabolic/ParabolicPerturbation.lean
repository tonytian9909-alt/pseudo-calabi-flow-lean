module

public import Kahler.Parabolic.ParabolicResponse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Principal perturbation and bounded nonlocal terms

Each heat estimate is used on [0,t], never on a future segment.
An exponential weight allows the zeroth-order term to be arbitrarily
large even on a prescribed finite interval.
-/
@[expose] public section
noncomputable section
namespace Kahler.Parabolic
open Set WeightedPath

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι D : E →L[ℝ] F} {T L C M η B r : ℝ} {a b : E} {f g : ℝ → F}
  {u v x y : ℝ → E} {S : Set E}

theorem Heat.weighted (h : Heat ι D L C) (ht : 0 < T) (hl : T ≤ L)
    (sol : Solves ι D T a f u) {q : ℝ → E} (hq : ContinuousOn q (Icc 0 T))
    (hm : 0 ≤ M) (he : 0 ≤ η) (cost : C*η ≤ 1/4) (hb : 0 ≤ B)
    {d : ℝ} (hd : 0 ≤ d)
    (high : ∀ s ∈ Icc 0 T, ‖f s - ι (q s)‖ ≤ B + η*(weight (rate C M) s*d))
    (low : ∀ s ∈ Icc 0 T, ‖q s‖ ≤ M*(weight (rate C M) s*d)) :
    ∀ t ∈ Icc 0 T, ‖u t‖ ≤ weight (rate C M) t * (C*(‖a‖+B) + d/2) := by
  intro t ts
  let k := rate C M
  have hk : 0 < k := rate_pos h.pos hm
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ts.2
  have hi : ∀ s ∈ Icc 0 t, ‖f s - ι (q s)‖ ≤ B + η*(weight k t*d) :=
    fun s hs => (high s (sub hs)).trans (by
      gcongr
      exact weight_mono hk.le hs.2)
  have lo : (∫ s in (0:ℝ)..t, ‖q s‖) ≤ M*d*(k⁻¹*weight k t) := by
    have cg : Continuous (fun s => M*d*weight k s) := continuous_const.mul (weight_cont k)
    calc
      _ ≤ ∫ s in (0:ℝ)..t, M*d*weight k s := by
        apply intervalIntegral.integral_mono_on ts.1
          ((hq.norm.mono sub).intervalIntegrable_of_Icc ts.1) (cg.intervalIntegrable _ _)
        intro s hs
        exact (low s (sub hs)).trans (by dsimp [k]; exact le_of_eq (by ring))
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_weight hk) (by positivity)
  have hc := h.pos
  calc
    _ ≤ C * (‖a‖ + (B + η*(weight k t*d))) + C * (M*d*(k⁻¹*weight k t)) :=
      (h.split ht hl sol hq ts hi).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left lo hc.le))
    _ = C*(‖a‖+B) + weight k t * ((C*η+C*M*k⁻¹)*d) := by ring
    _ ≤ weight k t * (C*(‖a‖+B)) + weight k t * ((1/2)*d) :=
      add_le_add (le_mul_of_one_le_left (by positivity) (one_le_weight hk.le ts.1))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (budget hc hm cost) hd)
          (weight_pos _ _).le)
    _ = _ := by unfold k; ring

/-- R takes values in the lower regularity space. Only R must be
Lipschitz with a small constant. Q returns to the domain E. -/
structure Perturbation (S : Set E) (T C η M : ℝ) (R : ℝ → E → F) (Q : ℝ → E → E) : Prop where
  principal : 0 ≤ η
  lower : 0 ≤ M
  small : C*η ≤ 1/4
  high : ContinuousOn (Function.uncurry R) (Icc 0 T ×ˢ S)
  low : ContinuousOn (Function.uncurry Q) (Icc 0 T ×ˢ S)
  high_diff : ∀ t ∈ Icc 0 T, ∀ a ∈ S, ∀ b ∈ S, ‖R t a - R t b‖ ≤ η * ‖a-b‖
  low_diff : ∀ t ∈ Icc 0 T, ∀ a ∈ S, ∀ b ∈ S, ‖Q t a - Q t b‖ ≤ M * ‖a-b‖

def source (ι : E →L[ℝ] F) (R : ℝ → E → F) (Q : ℝ → E → E) (f : ℝ → F) (u : ℝ → E)
    (t : ℝ) := f t + R t (u t) + ι (Q t (u t))

variable {R : ℝ → E → F} {Q : ℝ → E → E}
namespace Perturbation
variable (p : Perturbation S T C η M R Q)
include p

theorem continuous_source (ι : E →L[ℝ] F) (hf : ContinuousOn f (Icc 0 T))
    (hx : ContinuousOn x (Icc 0 T)) (mx : MapsTo x (Icc 0 T) S) :
    ContinuousOn (source ι R Q f x) (Icc 0 T) := by
  have m : MapsTo (fun t => (t,x t)) (Icc 0 T) (Icc 0 T ×ˢ S) := fun _ ht => ⟨ht,mx ht⟩
  have c := continuousOn_id.prodMk hx
  exact (hf.add (p.high.comp c m)).add (ι.continuous.comp_continuousOn (p.low.comp c m))


variable (h : Heat ι D L C) (ht : 0 < T) (hl : T ≤ L)
include h ht hl

theorem difference (cx : ContinuousOn x (Icc 0 T)) (mx : MapsTo x (Icc 0 T) S)
    (cy : ContinuousOn y (Icc 0 T)) (my : MapsTo y (Icc 0 T) S)
    (hu : Solves ι D T a (source ι R Q f x) u)
    (hv : Solves ι D T b (source ι R Q g y) v)
    (hb : 0 ≤ B) (fg : ∀ s ∈ Icc 0 T, ‖f s - g s‖ ≤ B)
    {d : ℝ} (hd : 0 ≤ d) (cl : Close (Icc 0 T) (weight (rate C M)) d x y) :
    Close (Icc 0 T) (weight (rate C M)) (C*(‖a-b‖+B)+d/2) u v := by
  let q (s : ℝ) := Q s (x s) - Q s (y s)
  have cq : ContinuousOn q (Icc 0 T) := by
    exact (p.low.comp (continuousOn_id.prodMk cx) (fun _ hs => ⟨hs,mx hs⟩)).sub
      (p.low.comp (continuousOn_id.prodMk cy) (fun _ hs => ⟨hs,my hs⟩))
  refine h.weighted ht hl (hu.sub hv) cq p.lower p.principal p.small hb hd ?_ ?_
  · intro s hs
    simp only [Pi.sub_apply, source, q, map_sub, add_sub_add_comm, add_sub_cancel_right]
    exact (norm_add_le _ _).trans (add_le_add (fg s hs)
      ((p.high_diff s hs _ (mx hs) _ (my hs)).trans
        (mul_le_mul_of_nonneg_left (cl s hs) p.principal)))
  · intro s hs
    exact (p.low_diff s hs _ (mx hs) _ (my hs)).trans
      (mul_le_mul_of_nonneg_left (cl s hs) p.lower)

theorem dependence (mx : MapsTo u (Icc 0 T) S) (my : MapsTo v (Icc 0 T) S)
    (hu : Solves ι D T a (source ι R Q f u) u)
    (hv : Solves ι D T b (source ι R Q g v) v)
    (hb : 0 ≤ B) (fg : ∀ s ∈ Icc 0 T, ‖f s - g s‖ ≤ B) :
    Close (Icc 0 T) (weight (rate C M)) (2*(C*(‖a-b‖+B))) u v :=
  WeightedPath.estimate isCompact_Icc (weight_cont _).continuousOn
    (fun t _ => weight_pos _ t) hu.cont hv.cont
    (fun _ hd => p.difference h ht hl hu.cont mx hv.cont my hu hv hb fg hd)

theorem unique (mx : MapsTo u (Icc 0 T) S) (my : MapsTo v (Icc 0 T) S)
    (hu : Solves ι D T a (source ι R Q f u) u)
    (hv : Solves ι D T a (source ι R Q f v) v) : EqOn u v (Icc 0 T) := by
  intro t ts
  have e := p.dependence h ht hl mx my hu hv le_rfl (fun _ _ => by simp) t ts
  simpa [sub_eq_zero] using e

/-- Existence requires only a bound on the first iterate. The assumption
on S is local and permits the nonlinear operator to be defined arbitrarily
outside the admissible open set. -/
theorem solve [CompleteSpace E] (hf : ContinuousOn f (Icc 0 T)) (hr : 0 ≤ r)
    (domain : ∀ t ∈ Icc 0 T, ∀ z, ‖z‖ ≤ weight (rate C M) t*r → z ∈ S)
    {z : ℝ → E} (hz : Solves ι D T a (source ι R Q f 0) z)
    (init : ∀ t ∈ Icc 0 T, ‖z t‖ ≤ weight (rate C M) t*(r/2)) :
    ∃ u, Ball (Icc 0 T) (weight (rate C M)) r u ∧ Solves ι D T a (source ι R Q f u) u := by
  let W := weight (rate C M)
  let good := Ball (Icc 0 T) W r (E := E)
  have mem (x) (hx : good x) : MapsTo x (Icc 0 T) S := fun _ hs => domain _ hs _ (hx.2 _ hs)
  have zero : good 0 := ⟨continuousOn_const, fun t _ => by
    simpa only [Pi.zero_apply, norm_zero] using mul_nonneg (weight_pos (rate C M) t).le hr⟩
  have existsA (x) : ∃ v, good x → Solves ι D T a (source ι R Q f x) v := by
    by_cases hx : good x
    · obtain ⟨v, hv⟩ := h.solve T ht hl a _ (p.continuous_source ι hf hx.1 (mem x hx))
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose A hA using existsA
  have maps (x) (hx : good x) : good (A x) := by
    refine ⟨(hA x hx).cont, fun t ts => ?_⟩
    have hc : Close (Icc 0 T) W r x 0 := fun j hj => by
      simpa only [Pi.zero_apply, sub_zero] using hx.2 j hj
    have diff := p.difference h ht hl hx.1 (mem x hx) zero.1 (mem 0 zero)
      (hA x hx) hz le_rfl (fun _ _ => by simp) hr hc t ts
    simp only [sub_self, norm_zero, add_zero, mul_zero, zero_add] at diff
    exact (norm_le_norm_sub_add _ (z t)).trans
      ((add_le_add diff (init t ts)).trans (by unfold W; linarith))
  have lip (x y) (hx : good x) (hy : good y) (d : ℝ) (hd : 0 ≤ d)
      (cl : Close (Icc 0 T) W d x y) : Close (Icc 0 T) W (d/2) (A x) (A y) := by
    simpa only [sub_self, norm_zero, add_zero, mul_zero, zero_add] using
      p.difference h ht hl hx.1 (mem x hx) hy.1 (mem y hy) (hA x hx) (hA y hy)
        le_rfl (fun _ _ => by simp) hd cl
  obtain ⟨x,hx,eq⟩ := WeightedPath.fixed isCompact_Icc (weight_cont _).continuousOn
    (fun t _ => weight_pos _ t) hr A maps lip
  exact ⟨x,hx,(hA x hx).congr ht.le eq (Set.eqOn_refl _ _)⟩

end Perturbation
end Kahler.Parabolic
