module

public import Kahler.LocalPSH
public import Kahler.LocalSubmean

/-! # Pasting bounded plurisubharmonic competitors

At each point of an open patch take the larger of the two competitors.
Near each exterior point this function agrees with the original one.
The comparison required on the frontier need not be uniform.
-/
@[expose] public section
namespace Kahler.InverseCapacity
open Set Filter
open scoped Topology Classical

theorem NearBoundary.eventually_eq {X : Type*} [TopologicalSpace X]
    {U : Set X} {w P : X → ℝ} (near : NearBoundary U w P) {x : X} (hx : x ∉ U) :
    ∀ᶠ y in 𝓝 x, U.piecewise (fun z => max (P z) (w z)) P y = P y := by
  by_cases h : x ∈ closure U
  · have edge : x ∈ frontier U := ⟨h,fun i => hx (interior_subset i)⟩
    filter_upwards [eventually_nhdsWithin_iff.mp (near x edge)] with y hy
    by_cases m : y ∈ U
    · simp only [piecewise,ite_eq_left m,max_eq_left (hy m)]
    · simp only [piecewise,ite_eq_right m]
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with y hy
  have m : y ∉ U := fun i => hy (subset_closure i)
  simp only [piecewise,ite_eq_right m]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Set E} {P : D → ℝ}

/-- The local representative may vary from point to point. -/
theorem boundedPSH.of_local {C : ℝ} (bd : ∀ x, |P x| ≤ C)
    (loc : ∀ x : D, ∃ V ∈ 𝓝 x.val, ∃ g : E → ℝ, UpperSemicontinuousOn g V ∧
      CircleSubmeanOn V g ∧ EqOn g (extension D P) V) : boundedPSH D P := by
  have usc : UpperSemicontinuousOn (extension D P) D := by
    intro x hx a ha
    obtain ⟨V,hV,g,sc,_,eq⟩ := loc ⟨x,hx⟩
    have q := sc x (mem_of_mem_nhds hV) a ((eq (mem_of_mem_nhds hV)).trans_lt ha)
    rw [nhdsWithin_eq_nhds.mpr hV] at q
    filter_upwards [nhdsWithin_le_nhds q, nhdsWithin_le_nhds hV] with y hy mem
    exact (eq mem).symm.trans_lt hy
  refine ⟨⟨?_,
    CircleSubmeanOn.of_local usc (A := C) ?_ ?_⟩,C,bd⟩
  · simpa only [domRestrict_extension] using upperSemicontinuous_restrict_iff.mpr usc
  · intro x hx
    rw [extension_of_mem hx]
    exact bd _
  intro x hx
  obtain ⟨V,hV,g,_,p,eq⟩ := loc ⟨x,hx⟩
  exact ⟨V,hV,p.congr eq⟩

/-- A bounded PSH function admits all compact comparison patches. -/
theorem boundedPSH.pasting (op : IsOpen D) (hp : boundedPSH D P) :
    Pasting (localPSH D) P := by
  intro U ou w hw near
  apply localPSH_univ.mpr
  let V := Subtype.val '' U
  have vd : V ⊆ D := by rintro _ ⟨z,_,rfl⟩; exact z.property
  have vu : IsOpen V := op.isOpenMap_subtypeVal _ ou
  obtain ⟨A,ba⟩ := hp.2
  obtain ⟨B,bb⟩ := hw.2
  have u : UpperSemicontinuousOn (extension D P) D :=
    upperSemicontinuous_restrict_iff.mp (by rw [domRestrict_extension]; exact hp.1.1)
  obtain ⟨s,q⟩ := psh_domRestrict_iff.mp hw.1
  let F := U.piecewise (fun z => max (P z) (w z)) P
  change boundedPSH D F
  refine boundedPSH.of_local (C := max A B) ?_ ?_
  · intro x
    by_cases hx : x ∈ U
    · have eq : F x = max (P x) (w x) := by simp only [F,piecewise,ite_eq_left hx]
      rw [eq]
      rcases le_total (P x) (w x) with h|h
      · rw [max_eq_right h]
        have b : |extension D w x| ≤ B := bb ⟨x,⟨x,hx,rfl⟩⟩
        rw [extension_coe] at b
        exact b.trans (le_max_right _ _)
      · rw [max_eq_left h]
        exact (ba x).trans (le_max_left _ _)
    · simp only [F,piecewise,ite_eq_right hx]
      exact (ba x).trans (le_max_left _ _)
  intro x
  by_cases hx : x ∈ U
  · have p : CircleSubmeanOn V (extension D P) :=
      fun z v r hr sub => hp.1.2 z v r hr (fun t ht => vd (sub t ht))
    refine ⟨V,vu.mem_nhds ⟨x,hx,rfl⟩,_,(u.mono vd).sup s,
      p.max_of_usc q (u.mono vd) s (A := A) (B := B) ?_ (fun z hz => bb ⟨z,hz⟩),?_⟩
    · intro z hz
      rw [extension_of_mem (vd hz)]
      exact ba _
    rintro _ ⟨z,hz,rfl⟩
    simp only [extension_coe,F,piecewise,ite_eq_left hz]
  let S := {y | F y = P y}
  have m : S ∈ 𝓝 x := near.eventually_eq hx
  have sub : Subtype.val '' S ⊆ D := by rintro _ ⟨z,_,rfl⟩; exact z.property
  refine ⟨_,op.isOpenMap_subtypeVal.image_mem_nhds m,_,u.mono sub,
    fun z v r hr inc => hp.1.2 z v r hr (fun t ht => sub (inc t ht)),?_⟩
  rintro _ ⟨z,hz,rfl⟩
  simp only [extension_coe]
  exact (show F z = P z from hz).symm

end Kahler.InverseCapacity
