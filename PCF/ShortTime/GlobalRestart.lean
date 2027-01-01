module

public import PCF.CkAlphaEstimate.Endpoint

/-! # Global restart from an interior state

Only one positive regularization time is needed. The two pieces solve
the same autonomous equation at the join, so their one-sided derivatives
in the weaker space match there.
-/
@[expose] public section
namespace PCF.ParabolicTheory.Operator
open Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Operator E F}
  {u v : ℝ → E}

theorem Ready.unique_global (h : G.Ready) (hu : G.Solution u (Ici 0))
    (hv : G.Solution v (Ici 0)) (e : u 0 = v 0) : EqOn u v (Ici 0) := by
  intro t ht
  exact h.unique (T := t) (hu.restrict Icc_subset_Ici_self)
    (hv.restrict Icc_subset_Ici_self) e (right_mem_Icc.mpr ht)

theorem Ready.global_of_interior [CompleteSpace E] (h : G.Ready) {a : E} (ha : a ∈ G.U)
    (restart : ∀ {T : ℝ} {u : ℝ → E}, u 0 = a → G.Solution u (Ico 0 T) →
      ∀ t ∈ Ioo 0 T, ∃ v, v 0 = u t ∧ G.Solution v (Ici 0)) :
    ∃ u, u 0 = a ∧ G.Solution u (Ici 0) := by
  obtain ⟨r, hr, T, ht, start⟩ := h.local_start ha
  obtain ⟨u, ini, sol⟩ := start a (Metric.mem_ball_self hr)
  obtain ⟨τ, pos, lt⟩ := exists_between ht
  obtain ⟨v, init, whole⟩ := restart ini (sol.restrict Ico_subset_Icc_self) τ ⟨pos,lt⟩
  have shift : MapsTo (-τ + ·) (Ici τ) (Ici 0) :=
    fun _ hs => (neg_add_cancel τ).symm.le.trans (add_le_add_right hs _)
  obtain ⟨w, hw, left, _⟩ := (sol.restrict (Icc_subset_Icc_right lt.le)).join_at
    whole init isClosed_Ici (Subset.refl _) shift
  rw [Icc_union_Ici_eq_Ici pos.le] at hw
  exact ⟨w, (left (left_mem_Icc.mpr pos.le)).symm.trans ini, hw⟩

end PCF.ParabolicTheory.Operator
