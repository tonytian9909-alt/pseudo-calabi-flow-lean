module

public import PCF.ShortTime.Nonlinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local existence and uniform lifespans for nearby data

Chen–Zheng 5.1 and 5.2: construction of a solution.

The first response to the constant residual starts at zero. Strong
continuity of this one path gives a lifetime for a whole neighborhood.
At an equilibrium this response is identically zero on any fixed horizon.
-/
@[expose] public section
noncomputable section
namespace PCF.ParabolicTheory.Operator
open Set Metric Kahler.Parabolic Kahler.WeightedPath

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Operator E F} {a b : E}
  {T L r : ℝ} {u v : ℝ → E}

def offset (a : E) (u : ℝ → E) (t : ℝ) := u t - a

namespace Chart
variable (c : G.Chart a L)

theorem mem {x : E} : x-a ∈ closedBall 0 c.ρ ↔ x ∈ closedBall a c.ρ := by
  simp [mem_closedBall, dist_eq_norm]

theorem to_heat (sol : G.Solution u (Icc 0 T)) (dom : MapsTo u (Icc 0 T) (closedBall a c.ρ)) :
    Solves G.ι c.D T (u 0-a) (G.forcing a c.D (offset a u)) (offset a u) := by
  have cont : ContinuousOn (offset a u) (Icc 0 T) := sol.cont.sub continuousOn_const
  refine ⟨cont, rfl, (c.perturbation T).continuous_source G.ι continuousOn_const cont
    (fun _ ht => c.mem.mpr (dom ht)), ?_⟩
  intro t ht
  rw [residual, offset, add_sub_cancel]
  simpa only [offset, map_sub] using! (sol.deriv t ht).sub_const (G.ι a)

theorem of_heat (sol : Solves G.ι c.D T (b-a) (G.forcing a c.D v) v)
    (dom : MapsTo v (Icc 0 T) (closedBall 0 c.ρ)) :
    let x := fun t => a + v t
    x 0 = b ∧ G.Solution x (Icc 0 T) ∧ MapsTo x (Icc 0 T) (closedBall a c.ρ) := by
  intro x
  have memx : MapsTo x (Icc 0 T) (closedBall a c.ρ) := by
    intro t ht
    simpa [mem_closedBall, x] using dom ht
  refine ⟨by simp [x,sol.initial], ⟨continuousOn_const.add sol.cont,
    fun _ ht => c.inside (memx ht), ?_⟩,memx⟩
  intro t ht
  have d := sol.deriv t ht
  rw [residual] at d
  simpa only [x, map_add] using! d.const_add (G.ι a)

theorem dependence (ht : 0 < T) (hl : T ≤ L) (su : G.Solution u (Icc 0 T))
    (sv : G.Solution v (Icc 0 T)) (du : MapsTo u (Icc 0 T) (closedBall a c.ρ))
    (dv : MapsTo v (Icc 0 T) (closedBall a c.ρ)) (t) (ts : t ∈ Icc 0 T) :
    ‖u t - v t‖ ≤ weight (rate c.C c.M) t * (2 * (c.C * ‖u 0 - v 0‖)) := by
  have e := (c.perturbation T).dependence c.heat ht hl (fun _ hs => c.mem.mpr (du hs))
    (fun _ hs => c.mem.mpr (dv hs)) (c.to_heat su du) (c.to_heat sv dv)
    le_rfl (fun _ _ => by simp) t ts
  simpa only [offset, sub_sub_sub_cancel_right, add_zero] using e

def radius (R : ℝ) := min R c.ρ / weight (rate c.C c.M) L

theorem radius_pos (hr : 0 < r) : 0 < c.radius r :=
  div_pos (lt_min hr c.pos) (weight_pos _ _)

theorem radius_le {t : ℝ} (hr : 0 < r) (ht : t ≤ L) :
    weight (rate c.C c.M) t * c.radius r ≤ min r c.ρ := by
  have h := weight_mono (rate_pos c.heat.pos c.M.coe_nonneg).le ht
  exact (mul_le_mul_of_nonneg_right h (c.radius_pos hr).le).trans_eq
    (mul_div_cancel₀ _ (weight_pos _ _).ne')

variable [CompleteSpace E]

/-- The radius for the perturbation of the initial value is fixed before
the initial value is chosen. The first response has zero initial value. -/
theorem start (ht : 0 < T) (hl : T ≤ L) (hr : 0 < r)
    (first : Solves G.ι c.D T 0 (fun _ => G.velocity a) v)
    (small : ∀ t ∈ Icc 0 T, ‖v t‖ ≤ c.radius r/4)
    (hb : ‖b-a‖ ≤ c.radius r/(4*c.C)) :
    ∃ u, u 0 = b ∧ G.Solution u (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, ‖u t-a‖ ≤ min r c.ρ := by
  obtain ⟨z,hz⟩ := c.heat.solve T ht hl (b-a) (fun _ => G.velocity a) continuousOn_const
  have hc := c.heat.pos
  have f0 : G.forcing a c.D 0 = (fun _ => G.velocity a) := by
    funext t
    simpa using G.residual a c.D 0 t
  have init (t) (ts : t ∈ Icc 0 T) :
      ‖z t‖ ≤ weight (rate c.C c.M) t * (c.radius r/2) := by
    have d := c.heat.schauder T ht hl _ _ _ (hz.sub first) t ts 0 (by simp)
    simp only [Pi.sub_apply, sub_zero, add_zero] at d
    have d' := (le_div_iff₀ (by positivity : 0 < 4*c.C)).mp hb
    exact (norm_le_norm_sub_add (z t) (v t)).trans ((add_le_add d (small t ts)).trans
      (le_trans (by linarith only [d']) (le_mul_of_one_le_left (half_pos (c.radius_pos hr)).le
        (one_le_weight (rate_pos hc c.M.coe_nonneg).le ts.1))))
  have dom (t) (ts : t ∈ Icc 0 T) (x : E)
      (hx : ‖x‖ ≤ weight (rate c.C c.M) t * c.radius r) : x ∈ closedBall 0 c.ρ := by
    rw [mem_closedBall, dist_zero_right]
    exact hx.trans ((c.radius_le hr (ts.2.trans hl)).trans (min_le_right _ _))
  rw [← f0] at hz
  obtain ⟨w,hw,sol⟩ := (c.perturbation T).solve c.heat ht hl
    (f := 0) continuousOn_const (c.radius_pos hr).le dom hz init
  obtain ⟨ini,s,_⟩ := c.of_heat sol (fun t ts => dom t ts _ (hw.2 t ts))
  refine ⟨_,ini,s,fun t ts => ?_⟩
  rw [add_sub_cancel_left]
  exact (hw.2 _ ts).trans (c.radius_le hr (ts.2.trans hl))


/-- A time chosen from a single continuous response works for a whole
neighborhood. No uniform continuity on a bounded Banach ball is used. -/
theorem short_time (hl : 0 < L) (hr : 0 < r) :
    ∃ T : ℝ, 0 < T ∧ T ≤ L ∧ ∀ b : E, ‖b-a‖ ≤ c.radius r/(4*c.C) →
      ∃ u, u 0 = b ∧ G.Solution u (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, ‖u t-a‖ ≤ min r c.ρ := by
  obtain ⟨v,hv⟩ := c.heat.solve L hl le_rfl 0 (fun _ => G.velocity a) continuousOn_const
  obtain ⟨δ,hd,hδ⟩ := Metric.continuousWithinAt_iff.mp (hv.cont 0 (left_mem_Icc.mpr hl.le))
    (c.radius r / 4) (div_pos (c.radius_pos hr) (by norm_num))
  let T := min (δ/2) L
  have ht := lt_min (half_pos hd) hl
  have sub : T ≤ L := min_le_right _ _
  refine ⟨T,ht,sub,fun b => c.start ht sub hr (hv.restrict sub) ?_⟩
  intro t ts
  have e := hδ (Icc_subset_Icc_right sub ts)
    (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ts.1]
        exact ts.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hd)))
  simpa [hv.initial] using e.le

/-- At a stationary state the first response vanishes. For any fixed
positive horizon, small initial data remain in the prescribed ball.
The radius may decay exponentially with the horizon. -/
theorem equilibrium (hl : 0 < L) (hr : 0 < r) (eq : G.velocity a = 0)
    (hb : ‖b-a‖ ≤ c.radius r/(4*c.C)) :
    ∃ u, u 0 = b ∧ G.Solution u (Icc 0 L) ∧ ∀ t ∈ Icc 0 L, ‖u t-a‖ ≤ min r c.ρ := by
  refine c.start hl le_rfl hr (v := 0) ?_ ?_ hb
  · rw [eq]
    exact Solves.zero
  · intro t _
    simpa using (div_pos (c.radius_pos hr) (by norm_num : (0:ℝ) < 4)).le

end Chart
end PCF.ParabolicTheory.Operator
