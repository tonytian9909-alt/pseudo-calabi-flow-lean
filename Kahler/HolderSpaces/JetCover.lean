module

public import Kahler.PieceInterior
public import Kahler.HolderSpaces.LittleJet

/-! # Little Hölder jets on a complex cover

Each local value field is the restriction of a single global scalar field.
This closed compatibility condition suffices: differentiation on the
interiors and continuity up to their closures determine the two derivative
fields, including on overlaps. No separate gluing conditions for them are
needed.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Partition
open Little

variable {ι κ X : Type*} [Fintype ι] [Fintype κ] [MetricSpace X]
  {a : ComplexCover ι κ X} (w : a.Partition)

abbrev StrongFields (β : ℝ) := Space β X ℝ × (∀ i, Jet β (w.piece i) ℝ)

def strongGraph (β : ℝ) : Submodule ℝ (w.StrongFields β) where
  carrier := {p | ∀ i, ∀ y : w.piece i, ev (a.e i y) p.1 = Jet.ev y (p.2 i)}
  zero_mem' _ _ := rfl
  add_mem' hp hq i y := congrArg₂ (· + ·) (hp i y) (hq i y)
  smul_mem' c _ hp i y := congrArg (c • ·) (hp i y)

abbrev Strong (β : ℝ) := ↥(w.strongGraph β)

theorem strongGraph_closed (β : ℝ) :
    IsClosed (w.strongGraph β : Set (w.StrongFields β)) := by
  change IsClosed {p : w.StrongFields β | ∀ i, ∀ y : w.piece i,
    ev (a.e i y) p.1 = Jet.ev y (p.2 i)}
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun i => ?_
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun y => isClosed_eq ((ev _).continuous.comp continuous_fst)
    ((Jet.ev y).continuous.comp ((continuous_apply i).comp continuous_snd))

instance [CompactSpace X] (i : κ) : CompactSpace (w.piece i) :=
  isCompact_iff_compactSpace.mp (w.piece_compact i)

instance [CompactSpace X] (β : ℝ) : CompleteSpace (w.Strong β) :=
  (w.strongGraph_closed β).completeSpace_coe

def inclusion (β : ℝ) : w.Strong β →L[ℝ] Space β X ℝ :=
  (ContinuousLinearMap.fst ℝ _ _).comp (w.strongGraph β).subtypeL

def pieceJet (β : ℝ) (i : κ) : w.Strong β →L[ℝ] Jet β (w.piece i) ℝ :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (w.strongGraph β).subtypeL)

theorem ev_pieceJet {β : ℝ} (v : w.Strong β) (i : κ) (y : w.piece i) :
    ev (a.e i y) (w.inclusion β v) = Jet.ev y (w.pieceJet β i v) :=
  v.property i y

theorem inclusion_injective (β : ℝ) : Function.Injective (w.inclusion β) := by
  intro u v e
  refine Subtype.ext (Prod.ext e (funext fun i => ?_))
  exact Jet.sep (w.piece_dense i) (w.pieceJet β i u) (w.pieceJet β i v)
    fun y => by rw [← w.ev_pieceJet, ← w.ev_pieceJet, e]

theorem twice_strong {β : ℝ} (v : w.Strong β) :
    a.Twice (fun x => ev x (w.inclusion β v)) :=
  w.twice_of_piece fun i => (w.pieceJet β i v).contDiffOn (w.ev_pieceJet v i)

def strongConst (β c : ℝ) : w.Strong β :=
  let p : Space β X ℝ := lift (fun _ => c) continuous_const (by
    rw [show quotient β (fun _ : X => c) = fun _ => 0 by
      funext z
      simp [quotient]]
    exact continuous_const)
  ⟨(p, fun _ => Jet.const c), fun _ _ => rfl⟩

@[simp] theorem ev_strongConst (β c : ℝ) (x : X) :
    ev x (w.inclusion β (w.strongConst β c)) = c := rfl

instance [Nonempty X] (β : ℝ) : Nontrivial (w.Strong β) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨w.strongConst β 0, w.strongConst β 1, fun e =>
    zero_ne_one (congrArg (fun v => ev x (w.inclusion β v)) e)⟩

end Kahler.ComplexCover.Partition
