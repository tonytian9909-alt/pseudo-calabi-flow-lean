module

public import Kahler.RelativeSupremum
public import Kahler.BoundedPSH
public import Kahler.ExtremalRegularization
public import Kahler.SubmeanMaximum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # A hyperconvex neighborhood from a relative extremal function

Only the values on the interior of the compact obstacle are used.
The exhaustion of the outer domain keeps a fixed negative sublevel
away from the boundary. The inner estimate is applied to a smooth
majorant on a neighborhood of that compact sublevel and the test set.
-/
@[expose] public section
noncomputable section
namespace Kahler.InverseCapacity
open Set MeasureTheory
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {Ω A K F : Set E} {H : Set Ω} {h : Ω → ℝ} {c : ℝ}

theorem UpperRegularization.boundary (reg : UpperRegularization (relativeSup (boundedPSH Ω) H) h)
    (dom : Hyperconvex Ω) (ch : IsCompact H) (ne : H.Nonempty) : ZeroLowerBoundary h := by
  obtain ⟨v,p,bd,ob,out⟩ := dom.barrier ch ne
  have bv : boundedPSH Ω v :=
    ⟨p,1,fun x => abs_le.mpr ⟨(bd x).1,(bd x).2.trans zero_le_one⟩⟩
  exact out.mono ((le_relativeSup bv (fun x => (bd x).2) ob).trans reg.major)

/-- The quantitative input only concerns smooth functions on a
neighborhood of K. The conclusion concerns the original, possibly
discontinuous, extremal. -/
theorem UpperRegularization.shrink [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    [LocallyConnectedSpace E] (ν : Measure E) [ν.IsAddHaarMeasure]
    (reg : UpperRegularization (relativeSup (boundedPSH Ω) H) h) (dom : Hyperconvex Ω)
    (ch : IsCompact H) (ne : (interior H).Nonempty) (p : psh Ω h)
    (ck : IsCompact K) (ko : K ⊆ Ω) (cf : IsCompact F) (fo : F ⊆ Ω)
    (contact : ∀ x : Ω, x.val ∈ F → x ∈ interior H)
    (ac : IsConnected A) (ak : A ⊆ K) (hc : 0 < c)
    (gain : ∀ O : Set E, IsOpen O → K ⊆ O → ∀ u : E → ℝ,
      ContDiff ℝ ∞ u → ContinuousPSHOn O u → (∀ x ∈ K, u x < 0) →
      (∀ x ∈ F, u x ≤ -(1/2:ℝ)) → ∀ x ∈ A, u x ≤ -c) :
    ∃ V : Set E, Hyperconvex V ∧ A ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ Ω ∧
      ∀ x : Ω, x.val ∈ closure V → h x < -(c/3) := by
  have bd := reg.mem (boundedPSH_const Ω (-1))
  have eq {y : Ω} (hy : y ∈ interior H) := reg.eq_neg_one (boundedPSH_const Ω (-1)) hy
  obtain ⟨z,hz⟩ := ne
  have neg := p.strict_negative dom.isOpen dom.isConnected bd
    ⟨z,(eq hz).trans_lt (neg_lt_zero.mpr zero_lt_one)⟩
  let γ := c/3
  have hg : 0 < γ := div_pos hc (by norm_num)
  obtain ⟨L,cl,away⟩ := reg.boundary dom ch ⟨z,interior_subset hz⟩ (2*γ) (by positivity)
  let S := K ∪ (Subtype.val '' L : Set E)
  have cs : IsCompact S := ck.union (cl.image continuous_subtypeVal)
  have so : S ⊆ Ω := union_subset ko (image_subset_iff.mpr fun x _ => x.property)
  obtain ⟨O,u,oo,near,sub,sm,ps,above,touch⟩ := p.smooth_extremal ν dom.isOpen
    bd neg cs so cf fo (fun x hx => eq (contact x hx))
  have ki : K ⊆ O := subset_union_left.trans near
  have bound := gain O oo ki u sm ps (fun x hx => (above ⟨x,ko hx⟩ (ki hx)).2) touch
  have held : {x | x ∈ O ∧ u x < -(2*γ)} ⊆ S := by
    intro x hx
    let y : Ω := ⟨x,sub hx.1⟩
    exact Or.inr ⟨y,by_contradiction fun out =>
      (away y out).not_gt ((above y hx.1).1.trans hx.2),rfl⟩
  have inner : A ⊆ {x | x ∈ O ∧ u x < -(2*γ)} := by
    intro x hx
    exact ⟨ki (ak hx),(bound x hx).trans_lt (by unfold γ; linarith only [hc])⟩
  obtain ⟨x,hx⟩ := ac.nonempty
  have d := sublevel_component oo sm.continuous.continuousOn cs near held ac.isPreconnected hx inner
  refine ⟨_,d.hyperconvex ps,d.contains,d.compact,d.inside.trans sub,?_⟩
  intro y hy
  exact ((above y (d.inside hy)).1.trans_le (d.le _ hy)).trans
    (by change -(2*γ) < -γ; linarith only [hg])

end Kahler.InverseCapacity
