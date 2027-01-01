module

public import Kahler.LocalPSH
public import Kahler.LocalMARestriction
import Mathlib.Topology.Compactness.LocallyCompact

/-! # Compact and local tests for maximality

Błocki compares off a compact subset of the domain. The obstacle
argument compares near the boundary of an interior open set.
-/
@[expose] public section
namespace Kahler.InverseCapacity
open Set Filter MeasureTheory Topology
open scoped Classical

def CompactMaximal {X : Type*} [TopologicalSpace X] (A : (X → ℝ) → Prop) (u : X → ℝ) : Prop :=
  ∀ w, A w → ∀ K : Set X, IsCompact K → (∀ x, x ∉ K → w x ≤ u x) → w ≤ u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {D U : Set E}
  {O R : Set D} {u w : D → ℝ}

theorem localPSH.mono (h : localPSH D O w) (sub : R ⊆ O) : localPSH D R w :=
  boundedPSH.restrict h (image_mono sub)

theorem localPSH_inclusion (s : U ⊆ D) :
    localPSH D (range (inclusion s)) w ↔ boundedPSH U (w ∘ inclusion s) := by
  have eq : (Subtype.val : D → E) '' range (inclusion s) = U := by
    rw [← range_comp]
    exact Subtype.range_coe
  rw [localPSH,eq]
  have f : U.domRestrict (extension D w) = w ∘ inclusion s :=
    funext fun x => extension_of_mem (s x.property)
  rw [f]

/-- Paste a local competitor into the original domain. Its possible
excess is confined to a compact subset of the smaller domain. -/
theorem CompactMaximal.to_local (s : U ⊆ D)
    (h : CompactMaximal (boundedPSH U) (u ∘ inclusion s))
    (paste : Pasting (localPSH D) u) :
    MaximalOn (localPSH D) (range (inclusion s)) u := by
  intro V vo cv sub f pf near x hx
  let g := V.piecewise (fun y => max (u y) (f y)) u
  have pg : boundedPSH U (g ∘ inclusion s) :=
    (localPSH_univ.mp (paste V vo f pf near)).restrict s
  have ck := (IsEmbedding.inclusion s).isInducing.isCompact_preimage' cv sub
  have le : g ∘ inclusion s ≤ u ∘ inclusion s := by
    refine h _ pg _ ck ?_
    intro y hy
    have out : inclusion s y ∉ V := fun a => hy (subset_closure a)
    simp only [Function.comp_apply,g,piecewise,ite_eq_right out,le_refl]
  obtain ⟨z,rfl⟩ := sub (subset_closure hx)
  have bound := le z
  simp only [Function.comp_apply,g,piecewise,ite_eq_left hx] at bound
  exact (le_max_right _ _).trans bound

/-- Conversely, enlarge the exceptional compact set slightly before
testing the local boundary condition. -/
theorem MaximalOn.to_compact [LocallyCompactSpace E] (od : IsOpen D) (ou : IsOpen U)
    (s : U ⊆ D) (h : MaximalOn (localPSH D) (range (inclusion s)) u) :
    CompactMaximal (boundedPSH U) (u ∘ inclusion s) := by
  let := od.locallyCompactSpace
  intro f pf K ck out x
  by_cases hx : x ∈ K
  · let ι := inclusion s
    let g (z : D) := extension U f z.val
    have eq : g ∘ ι = f := funext fun y => extension_coe y
    have pg : localPSH D (range ι) g := (localPSH_inclusion s).mpr (eq.symm ▸ pf)
    have comp := ck.image (continuous_inclusion s)
    have op : IsOpen (range ι) := by
      rw [show ι = inclusion s from rfl,range_inclusion]
      exact ou.preimage continuous_subtypeVal
    obtain ⟨L,cl,inc,sub⟩ := exists_compact_between comp op (image_subset_range _ _)
    have ci := closure_minimal (interior_subset (s := L)) cl.isClosed
    have fit := interior_subset.trans sub
    have near : NearBoundary (interior L) g u := by
      intro a ha
      rw [isOpen_interior.frontier_eq] at ha
      have away : a ∈ (ι '' K)ᶜ := fun ak => ha.2 (inc ak)
      filter_upwards [nhdsWithin_le_nhds (comp.isClosed.isOpen_compl.mem_nhds away),
        self_mem_nhdsWithin] with y hy mem
      obtain ⟨z,rfl⟩ := fit mem
      rw [show g (ι z) = f z from congrFun eq z]
      exact out z (fun hz => hy (mem_image_of_mem ι hz))
    rw [← congrFun eq x]
    exact h _ isOpen_interior (cl.of_isClosed_subset isClosed_closure ci)
      (ci.trans sub) g (pg.mono fit) near (ι x) (inc (mem_image_of_mem ι hx))
  exact out x hx

/-- Błocki, Vienna notes, Theorem 3.11, restricted to bounded functions.
The compact comparison can use bounded competitors: truncate from below
at a lower bound for u, and use upper semicontinuity on K. -/
def LocalMaximality (m : ℕ) : Prop :=
  ∀ Ω : Set (Fin m → ℂ), IsOpen Ω → ∀ v, boundedPSH Ω v →
    ∀ μ, IsLocalMA v μ → (CompactMaximal (boundedPSH Ω) v ↔ μ univ = 0)

/-- Apply the cited theorem on the actual open region and transport
its zero mass back to the measure on the original domain. -/
theorem LocalMaximality.iff_on {m : ℕ} {Ω : Set (Fin m → ℂ)} {f : Ω → ℝ}
    {μ : Measure Ω} {S : Set Ω} (ref : LocalMaximality m) (op : IsOpen Ω)
    (p : boundedPSH Ω f) (ma : IsLocalMA f μ) (paste : Pasting (localPSH Ω) f)
    (os : IsOpen S) : MaximalOn (localPSH Ω) S f ↔ μ S = 0 := by
  let V := (Subtype.val : Ω → _) '' S
  have ov : IsOpen V := op.isOpenMap_subtypeVal _ os
  have s : V ⊆ Ω := by rintro _ ⟨x,_,rfl⟩; exact x.property
  have eq : range (inclusion s) = S := by
    rw [range_inclusion]
    exact preimage_image_eq _ Subtype.val_injective
  have emb := (IsOpenEmbedding.inclusion s (ov.preimage continuous_subtypeVal)).measurableEmbedding
  have cmp := ref V ov _ (p.restrict s) _ (ma.restrict ov s)
  rw [emb.comap_apply,image_univ,eq] at cmp
  constructor
  · intro h
    exact cmp.mp (MaximalOn.to_compact op ov s (eq.symm ▸ h))
  · intro h
    rw [← eq]
    exact (cmp.mpr h).to_local s paste

end Kahler.InverseCapacity
