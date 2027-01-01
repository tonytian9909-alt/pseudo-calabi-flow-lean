module

public import Kahler.HolderSpaces.JetCoordinates
public import Kahler.HolderSpaces.JetFamilyAt
public import Kahler.ChartTranslationLip
import Mathlib.Tactic.Choose

/-! # Continuous strong coordinates for parameter families

The inverse chart maps transfer the value estimates to the ambient
metric. The derivative fields stay in their own charts. Joint C³
regularity is sufficient for both steps on an open parameter set.
-/
@[expose] public section
namespace Kahler
open Set Filter Little
open scoped Topology

namespace Little
variable {A B W G : Type*} [TopologicalSpace A] [TopologicalSpace B]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {β : ℝ} {g : B → A} {b : B}

universe u

theorem FamilyAt.reparam {X : Type u} [MetricSpace X] {f : A → X → G} {x : X}
    (h : FamilyAt β f (g b) x) (ct : ContinuousAt g b) :
    FamilyAt β (fun q => f (g q)) b x := by
  have c {Y : Type u} [TopologicalSpace Y] (y : Y) :
      ContinuousAt (fun p : B × Y => (g p.1,p.2)) (b,y) :=
    (ct.comp continuousAt_fst).prodMk_nhds continuousAt_snd
  exact ⟨h.value.comp_of_eq (c x) rfl, h.inc.comp_of_eq (c (x,x)) rfl⟩

theorem JetFamilyAt.reparam [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : A → W → G} {x : W} (h : JetFamilyAt β f (g b) x) (ct : ContinuousAt g b) :
    JetFamilyAt β (fun q => f (g q)) b x :=
  ⟨((ct.comp (continuousAt_fst (p := (b,x)))).prodMk_nhds continuousAt_snd).eventually h.regular,
    h.value.reparam ct, h.first.reparam ct, h.second.reparam ct⟩

end Little

namespace ComplexCover.Coordinates
variable {I κ X E F : Type*} [Fintype I] [Fintype κ] [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {a : ComplexCover I κ X} {ι : E →L[ℝ] F} {r : Realization X F}
  (c : Coordinates a ι r) (lip : ∀ i, ChartBiLip (a.e i))

include c lip

/-- Lift a topological family from local value and derivative fields. -/
theorem lift_family {A : Type*} [TopologicalSpace A] {f : A → X → ℝ}
    (h : ∀ i p z, z ∈ (a.e i).source → JetFamilyAt r.β (fun q y => f q (a.e i y)) p z) :
    ∃ v : A → E, Continuous v ∧ ∀ p x, r.ev x (ι (v p)) = f p x := by
  have val (p : A) (x : X) : FamilyAt r.β f p x := by
    obtain ⟨i,hx⟩ := a.covers x
    let e := a.e i
    obtain ⟨K,s,hs,l⟩ := (lip i).2 x hx
    have ct : ContinuousAt (fun q : A × X => e.symm q.2) (p,x) :=
      (e.continuousAt_symm hx).comp continuousAt_snd
    apply ((h i p _ (e.map_target hx)).value.comp (g := fun _ => e.symm)
      r.pos ct ⟨K,?_⟩).congr
    · filter_upwards [continuousAt_snd.eventually (e.open_target.eventually_mem hx)] with q hq
      exact congrArg (f q.1) (e.right_inv hq).symm
    · filter_upwards [continuousAt_snd.fst.preimage_mem_nhds hs,
        continuousAt_snd.snd.preimage_mem_nhds hs] with q h₁ h₂
      exact l.dist_le_mul _ h₁ _ h₂
  obtain ⟨s,cs,es⟩ := exists_continuous_family val
  let w := c.pieces
  have jets (i : κ) : ∃ v : A → Jet r.β (w.piece i) ℝ, Continuous v ∧
      ∀ p, ∀ y : w.piece i, Jet.ev y (v p) = f p (a.e i y) :=
    JetFamilyAt.assemble (f := fun q y => f q (a.e i y))
      fun p y hy => h i p y (w.piece_subset i hy)
  choose v cv e using jets
  have glue (p : A) : (s p, fun i => v i p) ∈ w.strongGraph r.β :=
    fun i y => (es p _).trans (e i p y).symm
  let u : A → w.Strong r.β := fun p => ⟨_,glue p⟩
  have cu : Continuous u := (cs.prodMk (continuous_pi cv)).subtype_mk glue
  refine ⟨c.equiv.symm ∘ u, c.equiv.symm.continuous.comp cu, fun p x => ?_⟩
  rw [← c.ev, Function.comp_apply, c.equiv.apply_symm_apply]
  exact es p x

/-- The lift is continuous on the specified open set only. -/
theorem lift_joint {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {U : Set P} (op : IsOpen U) {f : P → X → ℝ}
    (h : ∀ i, ContDiffOn ℝ 3 (fun q : P × (I → ℂ) => f q.1 (a.e i q.2))
      (U ×ˢ (a.e i).source)) :
    ∃ v : P → E, ContinuousOn v U ∧ ∀ p ∈ U, ∀ x, r.ev x (ι (v p)) = f p x := by
  classical
  have reg (i : κ) (p : U) (z : I → ℂ) (hz : z ∈ (a.e i).source) :
      JetFamilyAt r.β (fun q : U => fun y => f q.val (a.e i y)) p z := by
    have jet := JetFamilyAt.of_contDiffAt (f := fun q y => f q (a.e i y)) r.pos r.lt
      ((h i).contDiffAt ((op.prod (a.e i).open_source).mem_nhds
        (show (p.val,z) ∈ U ×ˢ (a.e i).source from ⟨p.property,hz⟩)))
    exact jet.reparam (g := Subtype.val) continuous_subtypeVal.continuousAt
  obtain ⟨u,cu,e⟩ := c.lift_family lip (f := fun q : U => f q.val) reg
  let v : P → E := fun p => if hp : p ∈ U then u ⟨p,hp⟩ else 0
  have eq (p : P) (hp : p ∈ U) : v p = u ⟨p,hp⟩ := dite_eq_left hp
  refine ⟨v, continuousOn_iff_continuous_domRestrict.mpr
    (cu.congr fun p => (eq p p.property).symm), fun p hp x => ?_⟩
  rw [eq p hp]
  exact e ⟨p,hp⟩ x

end ComplexCover.Coordinates
end Kahler
