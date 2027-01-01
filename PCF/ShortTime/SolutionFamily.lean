module

public import PCF.Linearization.FiniteInterval

/-! # A common neighbourhood for the potential and weak velocity

The statement uses the evolution relation chosen by the application.
The auxiliary solver and its normalization appear only in the proof.
-/
@[expose] public section
noncomputable section
namespace PCF.ParabolicTheory
open Set Filter Metric Kahler.Parabolic Kahler.Parabolic.TimePath
open scoped ContDiff Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A single solution map over a ball, measured in the strong norm
for the potential and the weak norm for the time derivative. -/
def SolutionFamily (ι : E →L[ℝ] F) (solves : (ℝ → E) → Set ℝ → Prop)
    (a₀ : E) (T : ℝ) : Prop :=
  ∃ (r C : ℝ) (p : E → TimePath T E) (q : E → TimePath T F),
    0 < r ∧ 0 ≤ C ∧ ContDiffOn ℝ ∞ p (ball a₀ r) ∧ ContDiffOn ℝ ∞ q (ball a₀ r) ∧
    (∀ b ∈ ball a₀ r, read (p b) 0 = b ∧ solves (read (p b)) (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => ι (read (p b) s)) (read (q b) t) (Icc 0 T) t) ∧
      ∀ v, v 0 = b → solves v (Icc 0 T) → EqOn (read (p b)) v (Icc 0 T)) ∧
    ∀ b ∈ ball a₀ r, ∀ d ∈ ball a₀ r,
      ‖p b - p d‖ + ‖q b - q d‖ ≤ C * ‖b - d‖

theorem SolutionFamily.exists_solution {ι : E →L[ℝ] F}
    {solves : (ℝ → E) → Set ℝ → Prop} {a : E} {T : ℝ}
    (h : SolutionFamily ι solves a T) :
    ∃ u, u 0 = a ∧ solves u (Icc 0 T) ∧ ∀ v, v 0 = a → solves v (Icc 0 T) → EqOn u v (Icc 0 T) := by
  obtain ⟨_,_,p,_,hr,_,_,_,sol,_⟩ := h
  obtain ⟨start,s,_,uniq⟩ := sol a (mem_ball_self hr)
  exact ⟨read (p a),start,s,uniq⟩

theorem Operator.Theory.stable_family [CompleteSpace E] [CompleteSpace F]
    {G : Operator E F} (th : G.Theory) {solves : (ℝ → E) → Set ℝ → Prop}
    {u : ℝ → E} {T : ℝ} (ht : 0 < T)
    (eq : ∀ v, solves v (Icc 0 T) ↔ G.Solution v (Icc 0 T))
    (sol : solves u (Icc 0 T)) : SolutionFamily G.ι solves (u 0) T := by
  obtain ⟨U,p,q,op,hu,_,sp,sq,h⟩ :=
    th.smooth_on ht ((eq _).mp sol)
  have one : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  obtain ⟨B,V,hv,hp⟩ := ((sp.contDiffAt (op.mem_nhds hu)).of_le one).exists_lipschitzOnWith
  obtain ⟨D,W,hw,hq⟩ := ((sq.contDiffAt (op.mem_nhds hu)).of_le one).exists_lipschitzOnWith
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem (op.mem_nhds hu) (inter_mem hv hw))
  have inside : ball (u 0) r ⊆ U := sub.trans inter_subset_left
  refine ⟨r,B+D,p,q,hr,add_nonneg B.coe_nonneg D.coe_nonneg,sp.mono inside,sq.mono inside,?_,?_⟩
  · intro b hb
    obtain ⟨start,s,vel⟩ := h b (inside hb)
    refine ⟨start,(eq _).mpr s,?_,fun v ini sv =>
      th.ready.unique s ((eq _).mp sv) (start.trans ini.symm)⟩
    intro t ht'
    have d := s.deriv t ht'
    rw [at_mem (q b) ht',vel,← at_mem (p b) ht']
    exact d
  · intro b hb d hd
    rw [add_mul]
    exact add_le_add (lipschitzOnWith_iff_norm_sub_le.mp hp (sub hb).2.1 (sub hd).2.1)
      (lipschitzOnWith_iff_norm_sub_le.mp hq (sub hb).2.2 (sub hd).2.2)

end PCF.ParabolicTheory
