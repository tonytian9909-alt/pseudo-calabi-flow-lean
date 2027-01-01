module

public import PCF.Linearization.Trajectory
import Mathlib.Tactic.Positivity

/-! # Estimates with the weak velocity included in the norm -/
@[expose] public section
noncomputable section
namespace PCF.ParabolicTheory.Operator.Theory
open Set Filter Metric Kahler.Parabolic Kahler.Parabolic.TimePath
open scoped Topology ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {G : Operator E F} {u : ℝ → E} {T : ℝ} (th : G.Theory)
include th

/-- Global version of (5.33) for a fixed path. For a quantitative
single-chart constant use `Coefficients.estimate`. -/
theorem estimate (ht : 0 < T) (cu : ContinuousOn u (Icc 0 T)) (mu : MapsTo u (Icc 0 T) G.U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (v : ℝ → E) (f : ℝ → F), ContinuousOn f (Icc 0 T) →
      Strong G.ι (fun t => fderiv ℝ G.velocity (u t)) f v (Icc 0 T) →
      ∀ b : ℝ, (∀ t ∈ Icc 0 T, ‖f t‖ ≤ b) → ∀ t ∈ Icc 0 T,
        ‖v t‖ + ‖fderiv ℝ G.velocity (u t) (v t) + f t‖ ≤ K * (‖v 0‖ + b) := by
  have d := ((contDiffOn_infty_iff_fderiv_of_isOpen th.op).mp th.smooth).2.continuousOn
  exact (th.linearized ht cu mu).estimate (d.comp cu mu) ht

/-- Theorem 5.3 on one common open neighbourhood for all orders.
A germ at the reference datum alone would allow the neighbourhood to
depend on the differentiability order. Recenter at every nearby solution. -/
theorem smooth_on (ht : 0 < T) (s : G.Solution u (Icc 0 T)) :
    ∃ (U : Set E) (p : E → TimePath T E) (q : E → TimePath T F),
      IsOpen U ∧ u 0 ∈ U ∧ EqOn (read (p (u 0))) u (Icc 0 T) ∧
      ContDiffOn ℝ ∞ p U ∧ ContDiffOn ℝ ∞ q U ∧
      ∀ b ∈ U, read (p b) 0 = b ∧ G.Solution (read (p b)) (Icc 0 T) ∧
        ∀ t, q b t = G.velocity (p b t) := by
  obtain ⟨p,q,e,_,_,ev⟩ := th.dependence ht s
  obtain ⟨U,sub,op,ini⟩ := _root_.mem_nhds_iff.mp ev
  have atPoint (b) (hb : b ∈ U) : ContDiffAt ℝ ∞ p b ∧ ContDiffAt ℝ ∞ q b := by
    obtain ⟨i,sol,_⟩ := sub hb
    have germ := th.dependence ht sol
    unfold SmoothFamily at germ
    rw [i] at germ
    obtain ⟨v,w,_,sv,sw,near⟩ := germ
    have eq : ∀ᶠ x in 𝓝 b, p x = v x ∧ q x = w x := by
      filter_upwards [op.mem_nhds hb,near] with x hx ex
      obtain ⟨ip,sp,qp⟩ := sub hx
      have same := TimePath.ext (th.ready.unique sp ex.2.1 (ip.trans ex.1.symm))
      exact ⟨same,ContinuousMap.ext fun t => by rw [qp, ex.2.2, same]⟩
    exact ⟨sv.congr_of_eventuallyEq (eq.mono fun _ h => h.1),
      sw.congr_of_eventuallyEq (eq.mono fun _ h => h.2)⟩
  exact ⟨U,p,q,op,ini,e,fun b h => (atPoint b h).1.contDiffWithinAt,
    fun b h => (atPoint b h).2.contDiffWithinAt,fun _ h => sub h⟩

/-- Theorem 5.2 with constants chosen before the initial value. The extra
cap on the radius makes its decay as T tends to infinity explicit. -/
theorem finite {a : E} (ha : a ∈ G.U) (stat : G.velocity a = 0) (ht : 0 < T) :
    ∃ ε > 0, ε ≤ 1 / T ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ b : E, ‖b-a‖ ≤ ε →
      ∃ u, u 0 = b ∧ G.Solution u (Icc 0 T) ∧
        (∀ v, v 0 = b → G.Solution v (Icc 0 T) → EqOn u v (Icc 0 T)) ∧
        ∀ t ∈ Icc 0 T, ‖u t-a‖ + ‖G.velocity (u t)‖ ≤ C * ‖b-a‖ := by
  have base : G.Solution (fun _ => a) (Icc 0 T) :=
    ⟨continuousOn_const, fun _ _ => ha, fun t _ => by
      rw [stat]
      exact hasDerivWithinAt_const _ _ _⟩
  obtain ⟨p,q,e,sp,sq,s⟩ := th.dependence ht base
  have one : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  obtain ⟨B,U,hu,hp⟩ := (sp.of_le one).exists_lipschitzOnWith
  obtain ⟨K,V,hv,hq⟩ := (sq.of_le one).exists_lipschitzOnWith
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem s (inter_mem hu hv))
  refine ⟨min r (1/T),lt_min hr (by positivity),min_le_right _ _,B+K,
    add_nonneg B.coe_nonneg K.coe_nonneg,fun b hb => ?_⟩
  obtain ⟨⟨init,sol,vel⟩,ub,vb⟩ := sub (show b ∈ closedBall a r from by
    rw [mem_closedBall,dist_eq_norm]; exact hb.trans (min_le_left _ _))
  refine ⟨_,init,sol,fun v vb' sv => th.ready.unique sol sv (init.trans vb'.symm),fun t ts => ?_⟩
  have a₀ : p a ⟨t,ts⟩ = a := (at_mem _ ts).symm.trans (e ts)
  have q₀ : q a ⟨t,ts⟩ = 0 := (s.self_of_nhds.2.2 _).trans (by rw [a₀,stat])
  have l := lipschitzOnWith_iff_norm_sub_le.mp hp ub (mem_of_mem_nhds hu)
  have k := lipschitzOnWith_iff_norm_sub_le.mp hq vb (mem_of_mem_nhds hv)
  have l' := ((p b - p a).norm_coe_le_norm ⟨t,ts⟩).trans l
  have k' := ((q b - q a).norm_coe_le_norm ⟨t,ts⟩).trans k
  rw [at_mem _ ts, add_mul]
  simpa only [sub_apply, a₀, q₀, sub_zero, vel] using add_le_add l' k'

end PCF.ParabolicTheory.Operator.Theory
