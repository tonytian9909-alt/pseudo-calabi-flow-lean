module

public import Kahler.CoverPSH
import Kahler.CoverShift

/-! # The pointwise supremum of continuous competitors

Harmonic comparison passes to the supremum as soon as its continuity
has been proved. Only a single minorant is needed for the order lemmas.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Set

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {b : a.Potential} {f u : M → ℝ}

def envelope (b : a.Potential) (f : M → ℝ) (x : M) : ℝ :=
  sSup {r | ∃ u, b.ContinuousPSH u ∧ u ≤ f ∧ u x = r}

theorem ContinuousPSH.le_envelope (p : b.ContinuousPSH u) (h : u ≤ f) :
    u ≤ b.envelope f := by
  intro x
  have cap : BddAbove {r | ∃ g, b.ContinuousPSH g ∧ g ≤ f ∧ g x = r} := by
    refine ⟨f x,?_⟩
    rintro _ ⟨g,_,le,rfl⟩
    exact le x
  exact le_csSup cap ⟨u,p,h,rfl⟩

theorem ContinuousPSH.envelope_eq (p : b.ContinuousPSH u) : b.envelope u = u := by
  refine le_antisymm ?_ (p.le_envelope le_rfl)
  intro x
  refine csSup_le ⟨u x,u,p,le_rfl,rfl⟩ ?_
  rintro _ ⟨g,_,le,rfl⟩
  exact le x

variable (b)

theorem continuousPSH_const (c : ℝ) : b.ContinuousPSH (fun _ => c) := by
  simpa only [Pi.zero_apply,zero_sub,neg_neg] using
    (b.represents_self.shift (-c)).continuousPSH

theorem envelope_le_of_minorant (p : b.ContinuousPSH u) (sub : u ≤ f)
    {g : M → ℝ} (high : ∀ v, b.ContinuousPSH v → v ≤ f → v ≤ g) :
    b.envelope f ≤ g := by
  refine fun x => csSup_le ⟨u x,u,p,sub,rfl⟩ ?_
  rintro _ ⟨v,pv,le,rfl⟩
  exact high v pv le x

theorem envelope_le [CompactSpace M] (cf : Continuous f) : b.envelope f ≤ f := by
  obtain ⟨c,h⟩ := isCompact_univ.bddBelow_image cf.continuousOn
  exact b.envelope_le_of_minorant (b.continuousPSH_const c)
    (fun _ => h (mem_image_of_mem _ (mem_univ _))) (fun _ _ le => le)

theorem envelope_greatest [CompactSpace M] (cf : Continuous f)
    (cont : Continuous (b.envelope f)) :
    IsGreatest {v | b.ContinuousPSH v ∧ v ≤ f} (b.envelope f) := by
  refine ⟨⟨?_,b.envelope_le cf⟩,fun _ h => h.1.le_envelope h.2⟩
  intro i
  refine ⟨(b.smooth i).continuousOn.add (cont.comp_continuousOn (a.e i).continuousOn),?_⟩
  intro x v hv r hr inside h ch harm edge t ht
  let y := x + t • v
  obtain ⟨c,low⟩ := isCompact_univ.bddBelow_image cf.continuousOn
  have minor : (fun _ => c) ≤ f := fun _ => low (mem_image_of_mem _ (mem_univ _))
  change b.v i y + b.envelope f (a.e i y) ≤ h t
  apply le_sub_iff_add_le'.mp
  refine csSup_le ⟨c,_,b.continuousPSH_const c,minor,rfl⟩ ?_
  rintro _ ⟨g,pg,sub,rfl⟩
  apply le_sub_iff_add_le'.mpr
  refine (pg i).compare x v hv r hr inside h ch harm ?_ t ht
  intro z hz
  exact (add_le_add le_rfl (pg.le_envelope sub (a.e i (x + z • v)))).trans (edge z hz)

end Kahler.ComplexCover.Potential
