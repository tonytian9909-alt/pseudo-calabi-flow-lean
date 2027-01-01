module

public import Kahler.Parabolic.ParabolicResponse
import Mathlib.Topology.UnitInterval

/-! # Patching strong Cauchy problems on a compact time interval -/

@[expose] public section
namespace Kahler.Parabolic
open Set Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : E →L[ℝ] F} {W : ℝ → E →L[ℝ] F} {s r t : ℝ} {I J : Set ℝ}
  {f : ℝ → F} {u v : ℝ → E}

structure Strong (ι : E →L[ℝ] F) (W : ℝ → E →L[ℝ] F) (f : ℝ → F)
    (u : ℝ → E) (I : Set ℝ) : Prop where
  cont : ContinuousOn u I
  deriv : ∀ x ∈ I, HasDerivWithinAt (fun y => ι (u y)) (W x (u x) + f x) I x

namespace Strong

theorem restrict (h : Strong ι W f u I) (sub : J ⊆ I) : Strong ι W f u J :=
  ⟨h.cont.mono sub, fun x hx => (h.deriv x (sub hx)).mono sub⟩

theorem congr (h : Strong ι W f u I) (e : EqOn u v I) : Strong ι W f v I := by
  refine ⟨h.cont.congr e.symm, fun x hx => ?_⟩
  rw [← e hx]
  exact (h.deriv x hx).congr_of_mem (fun y hy => congrArg ι (e hy).symm) hx

theorem union (h : Strong ι W f u I) (k : Strong ι W f u J)
    (hi : IsClosed I) (hj : IsClosed J) : Strong ι W f u (I ∪ J) := by
  refine ⟨h.cont.union_of_isClosed k.cont hi hj, fun x hx => ?_⟩
  by_cases a : x ∈ I
  · by_cases b : x ∈ J
    · exact (h.deriv x a).union (k.deriv x b)
    exact (h.deriv x a).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨_,hj.compl_mem_nhds b,fun _ hy => hy.2.resolve_right hy.1⟩)
  exact (k.deriv x (hx.resolve_left a)).mono_of_mem_nhdsWithin
    (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨_,hi.compl_mem_nhds a,fun _ hy => hy.2.resolve_left hy.1⟩)

theorem translate (h : Strong ι W f u I) {c : ℝ} (m : MapsTo (c + ·) J I) :
    Strong ι (fun t => W (c+t)) (fun t => f (c+t)) (fun t => u (c+t)) J := by
  refine ⟨h.cont.comp (continuous_const.add continuous_id).continuousOn m, fun x hx => ?_⟩
  simpa only [one_smul] using! (h.deriv _ (m hx)).scomp x
    ((hasDerivAt_id' x).const_add c).hasDerivWithinAt m

end Strong

def WellPosed (ι : E →L[ℝ] F) (W : ℝ → E →L[ℝ] F) (s t : ℝ) : Prop :=
  ∀ (a : E) (f : ℝ → F), ContinuousOn f (Icc s t) →
    ∃ u, u s = a ∧ Strong ι W f u (Icc s t) ∧
      ∀ v, v s = a → Strong ι W f v (Icc s t) → EqOn u v (Icc s t)

namespace WellPosed

theorem shift (h : WellPosed ι (fun x => W (s+x)) 0 (t-s)) : WellPosed ι W s t := by
  intro a f hf
  have m : MapsTo (s + ·) (Icc 0 (t-s)) (Icc s t) := by
    intro x hx
    exact ⟨le_add_of_nonneg_right hx.1, by linarith [hx.2]⟩
  have n : MapsTo (-s + ·) (Icc s t) (Icc 0 (t-s)) := by
    intro x hx
    constructor <;> linarith [hx.1,hx.2]
  obtain ⟨u,ua,hu,eu⟩ := h a (fun x => f (s+x))
    (hf.comp (continuous_const.add continuous_id).continuousOn m)
  refine ⟨fun x => u (-s+x), by simpa using ua, ?_, ?_⟩
  · simpa only [add_neg_cancel_left] using hu.translate n
  intro v va hv x hx
  simpa only [add_neg_cancel_left] using eu (fun r => v (s+r)) (by simpa using va) (hv.translate m) (n hx)

theorem singleton : WellPosed ι W t t := by
  intro a f _
  rw [Icc_self]
  refine ⟨fun _ => a,rfl,⟨continuousOn_const,?_⟩,?_⟩
  · rintro x (rfl : x = t)
    let w := W x a + f x
    have d : HasDerivAt (fun y : ℝ => ι a + (y-x) • w) w x := by
      simpa only [one_smul] using!
        ((((hasDerivAt_id' x).sub_const x).smul_const w).const_add (ι a))
    exact d.hasDerivWithinAt.congr_of_mem (by simp) (by simp)
  · rintro v e _ x (rfl : x = t)
    exact e.symm

theorem glue (h : WellPosed ι W s r) (k : WellPosed ι W r t) (sr : s ≤ r) (rt : r ≤ t) :
    WellPosed ι W s t := by
  classical
  intro a f hf
  have i : Icc s r ⊆ Icc s t := Icc_subset_Icc_right rt
  have j : Icc r t ⊆ Icc s t := Icc_subset_Icc_left sr
  obtain ⟨u,ua,hu,eu⟩ := h a f (hf.mono i)
  obtain ⟨v,vr,hv,ev⟩ := k (u r) f (hf.mono j)
  let w (x : ℝ) := if x ≤ r then u x else v x
  have e : EqOn u w (Icc s r) := fun _ hx => (ite_eq_left hx.2).symm
  have d : EqOn v w (Icc r t) := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl | lt
    · simpa [w] using vr
    · exact (ite_eq_right lt.not_ge).symm
  have union := Icc_union_Icc_eq_Icc sr rt
  refine ⟨w, (e (left_mem_Icc.mpr sr)).symm.trans ua, ?_, ?_⟩
  · rw [← union]
    exact (hu.congr e).union (hv.congr d) isClosed_Icc isClosed_Icc
  intro z za hz
  have ez := eu z za (hz.restrict i)
  have vz := ev z (ez (right_mem_Icc.mpr sr)).symm (hz.restrict j)
  rw [← union]
  exact (e.symm.trans ez).union (d.symm.trans vz)

/-- The local hypothesis may use a different reference operator and
a different inverse bound at every point of the time interval. -/
theorem of_local (st : s ≤ t)
    (loc : ∀ x ∈ Icc s t, ∃ U ∈ 𝓝[Icc s t] x,
      ∀ a b, a < b → Icc a b ⊆ U → WellPosed ι W a b) :
    WellPosed ι W s t := by
  choose U nh part using fun x : Icc s t => loc x x.2
  have mem (x : Icc s t) : (Subtype.val ⁻¹' U x : Set (Icc s t)) ∈ 𝓝 x :=
    by
      have q := nh x
      rwa [← map_nhds_subtypeVal, mem_map] at q
  choose V sub op hV using fun x => mem_nhds_iff.mp (mem x)
  obtain ⟨z,hz,mono,⟨n,hn⟩,cover⟩ := exists_monotone_Icc_subset_open_cover_Icc st op
    (fun x _ => mem_iUnion.mpr ⟨x,hV x⟩)
  suffices ∀ m, WellPosed ι W s (z m) by simpa only [hn n le_rfl] using this n
  intro m
  induction m with
  | zero => rw [hz]; exact singleton
  | succ m ih =>
    have le : (z m).val ≤ (z (m+1)).val := mono (Nat.le_succ m)
    rcases le.eq_or_lt with e|lt
    · rw [← e]; exact ih
    obtain ⟨i,hi⟩ := cover m
    refine ih.glue (part i _ _ lt ?_) (z m).2.1 lt.le
    intro y hy
    have hy' : y ∈ Icc s t := ⟨(z m).2.1.trans hy.1, hy.2.trans (z (m+1)).2.2⟩
    exact sub i (hi (show (⟨y,hy'⟩ : Icc s t) ∈ Icc (z m) (z (m+1)) from ⟨hy.1,hy.2⟩))

end WellPosed
end Kahler.Parabolic
