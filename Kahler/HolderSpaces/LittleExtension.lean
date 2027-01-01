module

public import Kahler.FamilyJet
public import Kahler.HolderSpaces.LittleSupport
public import Kahler.ChartTranslationLip
import Kahler.FamilyComp
import Kahler.FamilyInterior
import Kahler.FamilyAlgebra

/-! # Zero extension of little Hölder fields through a chart

The support is confined to a fixed compact subset of the interior. At a point
of its image we can read the field in coordinates, and off the image the
whole family vanishes on one neighbourhood.
-/
@[expose] public section
noncomputable section
namespace Kahler.Little
open Set Filter
open scoped Topology

variable {W X : Type*} [MetricSpace W] [MetricSpace X]

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {β : ℝ}
  {e : OpenPartialHomeomorph W X} {K D : Set W}

variable [CompactSpace X] [CompactSpace ↥D]
  (hb : 0 < β) (lip : ChartBiLip e) (hk : IsCompact K)
  (sub : K ⊆ interior D) (src : D ⊆ e.source)

include hb lip hk sub src in
theorem extension_exists :
    ∃ T : supported β D K B →L[ℝ] Space β X B,
      (∀ u, ∀ z : D, ev (e z) (T u) = ev z u.val) ∧
      (∀ u, ∀ x ∉ e '' K, ev x (T u) = 0) := by
  classical
  let A := ↥(supported β D K B)
  let F (z : W) : A →L[ℝ] B :=
    if h : z ∈ D then (ev ⟨z,h⟩).comp (supported β D K B).subtypeL else 0
  let L := e.target.indicator (F ∘ e.symm)
  have val (z : D) (u : A) : L (e z) u = ev z u.val := by
    have hz := src z.property
    simp only [L, indicator_of_mem (e.map_source hz), Function.comp_apply, e.left_inv hz,
      F, dite_eq_left z.property]
    rfl
  have out (x : X) (hx : x ∉ e '' K) (u : A) : L x u = 0 := by
    by_cases ht : x ∈ e.target
    · by_cases hd : e.symm x ∈ D
      · let z : D := ⟨e.symm x,hd⟩
        have eq : e z = x := e.right_inv ht
        exact (congrArg (fun y => L y u) eq.symm).trans
          ((val z u).trans (u.property z (fun h => hx ⟨z,h,eq⟩)))
      · simp only [L, indicator_of_mem ht, Function.comp_apply, F, dite_eq_right hd]
        rfl
    · simp only [L, indicator_of_notMem ht]
      rfl
  have reg (u : A) (x : X) : FamilyAt β (fun a y => L y a) u x := by
    by_cases hx : x ∈ e '' K
    · obtain ⟨z,k,rfl⟩ := hx
      have hs := src (interior_subset (sub k))
      have ht := e.map_source hs
      have inner : e.symm (e z) ∈ interior D := by rw [e.left_inv hs]; exact sub k
      have d : FamilyAt β (fun a y => F y a) u (e.symm (e z)) := by
        apply FamilyAt.of_interior inner (u := fun a : A => a.val) continuous_subtypeVal
        intro a y hy
        simp only [F, dite_eq_left (interior_subset hy)]
        rfl
      obtain ⟨C,s,mem,hl⟩ := lip.2 _ ht
      have pull : FamilyAt β (fun a y => F (e.symm y) a) u (e z) := by
        refine d.comp (g := fun _ => e.symm) hb
          ((e.continuousAt_symm ht).comp (f := Prod.snd) (x := (u,e z)) continuousAt_snd) ⟨C,?_⟩
        filter_upwards [continuous_snd.fst.tendsto (u,e z,e z) mem,
          continuous_snd.snd.tendsto (u,e z,e z) mem] with p l r
        exact hl.dist_le_mul _ l _ r
      apply pull.congr
      filter_upwards [continuousAt_snd.eventually (e.open_target.eventually_mem ht)] with p hp
      rw [show L p.2 = F (e.symm p.2) from indicator_of_mem hp _]
    · have closed := (hk.image_of_continuousOn
        (e.continuousOn.mono ((sub.trans interior_subset).trans src))).isClosed
      have zero : FamilyAt β (fun _ : A => fun _ : X => (0 : B)) u x := by
        refine ⟨continuousAt_const, ?_⟩
        simp only [quotient, sub_self, smul_zero]
        exact continuousAt_const
      apply zero.congr
      filter_upwards [continuousAt_snd.eventually (closed.isOpen_compl.eventually_mem hx)] with p hp
      exact out _ hp _
  obtain ⟨T,ct,eq⟩ := exists_continuous_family reg
  let op : A →L[ℝ] Space β X B :=
    { toFun := T
      cont := ct
      map_add' := by
        intro u v
        apply sep
        intro x
        rw [map_add, eq, eq, eq, map_add]
      map_smul' := by
        intro c v
        apply sep
        intro x
        rw [map_smul, eq, eq, map_smul]
        rfl }
  exact ⟨op, fun u z => (eq u _).trans (val z u), fun u x hx => (eq u x).trans (out x hx u)⟩

def extend : supported β D K B →L[ℝ] Space β X B :=
  (extension_exists hb lip hk sub src).choose

theorem ev_extend (u : supported β D K B) (z : D) :
    ev (e z) (extend hb lip hk sub src u) = ev z u.val :=
  (extension_exists hb lip hk sub src).choose_spec.1 u z

theorem ev_extend_of_notMem (u : supported β D K B) {x : X} (hx : x ∉ e '' K) :
    ev x (extend hb lip hk sub src u) = 0 :=
  (extension_exists hb lip hk sub src).choose_spec.2 u x hx

end Kahler.Little
