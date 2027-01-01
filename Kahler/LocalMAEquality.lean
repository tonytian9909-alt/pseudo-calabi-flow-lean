module

public import Kahler.LocalMARestriction
public import Kahler.LocalSubmean

/-! # Equality up to a constant on an open set

The two global measures need not agree outside the comparison region.
No pointwise value on its frontier enters the proof.
-/
@[expose] public section
namespace Kahler.InverseCapacity
open Set MeasureTheory Topology Filter

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Set E}
  {f g : D → ℝ}

theorem boundedPSH.sub_const (p : boundedPSH D f) (c : ℝ) :
    boundedPSH D (fun x => f x - c) := by
  obtain ⟨p,C,b⟩ := p
  refine ⟨?_,C + |c|, fun x => (abs_sub _ _).trans (add_le_add_left (b x) _)⟩
  simpa only [one_mul,sub_eq_add_neg] using p.const_mul_add b zero_le_one (-c)

theorem boundedPSH.pointwise_max (p : boundedPSH D f) (q : boundedPSH D g) :
    boundedPSH D (fun x => max (f x) (g x)) := by
  obtain ⟨p,A,a⟩ := p
  obtain ⟨q,B,b⟩ := q
  refine ⟨⟨p.1.sup q.1,?_⟩,max A B,fun x => ?_⟩
  · have pu : UpperSemicontinuousOn (extension D f) D :=
      upperSemicontinuous_restrict_iff.mp (by rw [domRestrict_extension]; exact p.1)
    have qu : UpperSemicontinuousOn (extension D g) D :=
      upperSemicontinuous_restrict_iff.mp (by rw [domRestrict_extension]; exact q.1)
    have m := p.2.max_of_usc q.2 pu qu
      (fun x hx => (congrArg abs (extension_of_mem (v := f) hx)).trans_le (a _))
      (fun x hx => (congrArg abs (extension_of_mem (v := g) hx)).trans_le (b _))
    exact m.congr (fun x hx => by simp only [extension_of_mem hx])
  · change |max (f x) (g x)| ≤ max A B
    rcases le_total (f x) (g x) with h|h
    · rw [max_eq_right h]
      exact (b x).trans (le_max_right _ _)
    rw [max_eq_left h]
    exact (a x).trans (le_max_left _ _)

end

variable {m : ℕ} {D : Set (Fin m → ℂ)} {MA : (D → ℝ) → Measure D}
  {f g : D → ℝ} {μ : Measure D}

theorem IsLocalMA.sub_const (ma : IsLocalMA f μ) (c : ℝ) :
    IsLocalMA (fun x => f x - c) μ := by
  refine ⟨ma.locallyFinite,?_⟩
  intro U op ck sub w sm p lim b reg fit
  have cv := ma.weak U op ck sub (fun j x => w j x + c)
    (fun j => (sm j).add contDiff_const)
    (fun j => by simpa only [one_mul] using (p j).const_mul_add zero_lt_one c)
    (fun x hx => ⟨fun _ _ h => add_le_add_left ((lim x hx).1 h) _,by
      have mem := sub (subset_closure hx)
      simpa only [extension_of_mem mem, sub_add_cancel] using ((lim x hx).2.add_const c)⟩)
    b reg fit
  simpa only [LocalMixed.form_add_const] using cv

theorem LocalOperator.restrict_eq_of_sub_const (ma : LocalOperator D MA)
    (bt : LocalBedfordTaylor m) (od : IsOpen D) (pf : boundedPSH D f)
    (pg : boundedPSH D g) {O : Set D} (op : IsOpen O) {c : ℝ}
    (eq : EqOn g (fun x => f x - c) O) :
    (MA g).restrict O = (MA f).restrict O := by
  let U := Subtype.val '' O
  have ou : IsOpen U := od.isOpenMap_subtypeVal _ op
  have sub : U ⊆ D := by rintro _ ⟨z,_,rfl⟩; exact z.property
  have range_eq : range (inclusion sub) = O := by
    rw [range_inclusion]
    exact preimage_image_eq _ Subtype.val_injective
  obtain ⟨M,mu⟩ := bt.measures ou
  have same : g ∘ inclusion sub = fun x => (f ∘ inclusion sub) x - c := by
    funext x
    exact eq (show inclusion sub x ∈ O by rw [← range_eq]; exact mem_range_self x)
  have emb := (IsOpenEmbedding.inclusion sub (ou.preimage continuous_subtypeVal)).measurableEmbedding
  have loc := (ma _ pf.1 pf.2).restrict ou sub
  have equal := mu.identify ou ((pf.restrict sub).sub_const c) (loc.sub_const c)
  rw [← same,ma.restrict_eq mu ou sub pg] at equal
  simpa only [emb.map_comap,range_eq] using congrArg (Measure.map (inclusion sub)) equal

end Kahler.InverseCapacity
