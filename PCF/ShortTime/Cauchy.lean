module

public import PCF.ShortTime.Existence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! # Uniqueness on overlaps and simultaneous existence for compact families -/
@[expose] public section
namespace PCF.ParabolicTheory.Operator
open Set Metric Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Operator E F}
  {a : E} {T L s : ℝ} {u v : ℝ → E} {I J : Set ℝ}

/-- A frozen heat problem and spatial estimates at each admissible state. -/
def Ready (G : Operator E F) : Prop := ∀ a ∈ G.U, ∃ L, 0 < L ∧ Nonempty (G.Chart a L)

theorem Solution.translate (sol : G.Solution u I) (m : MapsTo (s + ·) J I) :
    G.Solution (fun t => u (s+t)) J := by
  refine ⟨sol.cont.comp (continuous_const.add continuous_id).continuousOn m,
    fun _ ht => sol.adm (m ht), ?_⟩
  intro t ht
  have e := (sol.deriv _ (m ht)).scomp t
    ((hasDerivAt_id' t).const_add s).hasDerivWithinAt m
  simpa only [one_smul] using! e

theorem Solution.near (sol : G.Solution u (Icc 0 T)) (hs : s ∈ Ico 0 T)
    {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ t ∈ Icc s (s+δ), u t ∈ closedBall (u s) r ∧ t ∈ Icc 0 T := by
  obtain ⟨d, hd, b⟩ := Metric.continuousWithinAt_iff.mp
    (sol.cont _ (Ico_subset_Icc_self hs)) r hr
  refine ⟨min (d/2) (T-s), lt_min (half_pos hd) (sub_pos.mpr hs.2), ?_⟩
  intro t ht
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp (sub_le_iff_le_add'.mpr ht.2)
  have hi : t ∈ Icc (0:ℝ) T := ⟨hs.1.trans ht.1, by linarith⟩
  exact ⟨(b hi (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
                   exact h₁.trans_lt (half_lt_self hd))).le, hi⟩

/-- Two paths agreeing at time s agree immediately to the right. No
global smallness hypothesis on either path is needed. -/
theorem Chart.local_unique (c : G.Chart (u s) L) (hl : 0 < L)
    (hu : G.Solution u (Icc 0 T)) (hv : G.Solution v (Icc 0 T))
    (hs : s ∈ Ico 0 T) (e : u s = v s) : {t | u t = v t} ∈ 𝓝[>] s := by
  obtain ⟨r,hr,h₁⟩ := hu.near hs c.pos
  obtain ⟨d,hd,h₂⟩ := hv.near hs c.pos
  let τ := min L (min r d)
  have hp : 0 < τ := lt_min hl (lt_min hr hd)
  have data (j) (hj : j ∈ Icc 0 τ) :
      s+j ∈ Icc 0 T ∧ u (s+j) ∈ closedBall (u s) c.ρ ∧ v (s+j) ∈ closedBall (u s) c.ρ := by
    obtain ⟨_, h⟩ := le_min_iff.mp hj.2
    obtain ⟨h₃,h₄⟩ := le_min_iff.mp h
    have h₀ := le_add_of_nonneg_right (a := s) hj.1
    obtain ⟨a,b⟩ := h₁ (s+j) ⟨h₀,add_le_add_right h₃ s⟩
    have z := (h₂ (s+j) ⟨h₀,add_le_add_right h₄ s⟩).1
    rw [← e] at z
    exact ⟨b,a,z⟩
  have m : MapsTo (s + ·) (Icc 0 τ) (Icc 0 T) := fun j hj => (data j hj).1
  refine mem_of_superset (Icc_mem_nhdsGT (lt_add_of_pos_right s hp)) ?_
  intro t ht
  have h := c.dependence hp (min_le_left _ _) (hu.translate m) (hv.translate m)
    (fun j hj => (data j hj).2.1) (fun j hj => (data j hj).2.2) (t-s)
    ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add'.mpr ht.2⟩
  simpa [e,sub_eq_zero] using h

theorem Ready.unique (h : G.Ready) (hu : G.Solution u (Icc 0 T))
    (hv : G.Solution v (Icc 0 T)) (e : u 0 = v 0) : EqOn u v (Icc 0 T) := by
  have cl : IsClosed ({t | u t = v t} ∩ Icc 0 T) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_eq hu.cont hv.cont
  apply cl.Icc_subset_of_forall_mem_nhdsWithin e
  intro s hs
  obtain ⟨L,hl,⟨c⟩⟩ := h (u s) (hu.adm (Ico_subset_Icc_self hs.2))
  exact c.local_unique hl hu hv hs.2 hs.1

theorem Ready.overlap (h : G.Ready) (hu : G.Solution u (Ico 0 T))
    (hv : G.Solution v (Ico 0 L)) (e : u 0 = v 0) :
    EqOn u v (Ico 0 T ∩ Ico 0 L) := by
  intro t ht
  exact h.unique (hu.restrict (Icc_subset_Ico_right ht.1.2))
    (hv.restrict (Icc_subset_Ico_right ht.2.2)) e (right_mem_Icc.mpr ht.1.1)

variable [CompleteSpace E]

theorem Ready.local_start (h : G.Ready) (ha : a ∈ G.U) :
    ∃ r > 0, ∃ T > 0, ∀ b ∈ ball a r, ∃ u, u 0 = b ∧ G.Solution u (Icc 0 T) := by
  obtain ⟨L,hl,⟨c⟩⟩ := h a ha
  obtain ⟨T,ht,_,start⟩ := c.short_time hl c.pos
  refine ⟨_,div_pos (c.radius_pos c.pos) (mul_pos (by norm_num : (0:ℝ) < 4) c.heat.pos),T,ht,?_⟩
  intro b hb
  obtain ⟨u, ini, sol, _⟩ := start b (by rw [← dist_eq_norm]; exact (mem_ball.mp hb).le)
  exact ⟨u,ini,sol⟩

/-- Interior regularity gives a density statement in the initial norm.
This uses one short trajectory at each point, with no uniform lifespan. -/
theorem Ready.dense_of_interior (h : G.Ready) {D : Set E}
    (reg : ∀ {T : ℝ} {u : ℝ → E}, G.Solution u (Ico 0 T) → MapsTo u (Ioo 0 T) D) :
    G.U ⊆ closure D := by
  intro a ha
  obtain ⟨r,hr,T,ht,start⟩ := h.local_start ha
  obtain ⟨u,ini,sol⟩ := start a (mem_ball_self hr)
  have zero : (0 : ℝ) ∈ closure (Ioo 0 T) := by
    rw [closure_Ioo ht.ne]
    exact left_mem_Icc.mpr ht.le
  have cont := (sol.cont 0 (left_mem_Icc.mpr ht.le)).mono Ioo_subset_Icc_self
  rw [← ini]
  exact closure_mono (reg (sol.restrict Ico_subset_Icc_self)).image_subset
    (cont.mem_closure_image zero)

/-- A finite subcover gives a uniform lifetime. Compactness here is
in the *realization* space, which can have a smaller Hölder exponent. -/
theorem Ready.uniform (h : G.Ready) {K : Set E} (hk : IsCompact K) (sub : K ⊆ G.U) :
    ∃ T > 0, ∀ b ∈ K, ∃ u, u 0 = b ∧ G.Solution u (Icc 0 T) := by
  choose r hr T ht start using fun a : K => h.local_start (sub a.property)
  obtain ⟨S, cover⟩ := hk.elim_finite_subcover (fun a : K => ball a.val (r a))
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩, mem_ball_self (hr _)⟩)
  by_cases ne : S.Nonempty
  · obtain ⟨i,_,least⟩ := S.exists_min_image T ne
    refine ⟨T i, ht i, fun b hb => ?_⟩
    obtain ⟨j,hj,bj⟩ := mem_iUnion₂.mp (cover hb)
    obtain ⟨u,ini,sol⟩ := start j b bj
    exact ⟨u,ini,sol.restrict (Icc_subset_Icc_right (least j hj))⟩
  · refine ⟨1,one_pos,fun b hb => ?_⟩
    obtain ⟨j,hj,_⟩ := mem_iUnion₂.mp (cover hb)
    exact (ne ⟨j,hj⟩).elim

end PCF.ParabolicTheory.Operator
