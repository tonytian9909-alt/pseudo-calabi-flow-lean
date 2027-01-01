module

public import Kahler.Pluripotential.CapacityPSH
public import Kahler.SublevelComponent
import Kahler.Pluripotential.PSHSubmean
import Kahler.LocalMAAffine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Hyperconvex domains and relative extremal barriers

The exhaustion is continuous and negative. Scaling it below -1 on
a compact set proves the boundary estimate for every majorant of
the relative envelope.
-/
@[expose] public section
noncomputable section
namespace Kahler
open InverseCapacity Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {Ω O V K A : Set E} {f : E → ℝ} {a : ℝ}

structure Hyperconvex (Ω : Set E) : Prop where
  isOpen : IsOpen Ω
  isConnected : IsConnected Ω
  bounded : Bornology.IsBounded Ω
  exhaustion : ∃ ρ : E → ℝ, ContinuousPSHOn Ω ρ ∧ (∀ x ∈ Ω, ρ x < 0) ∧
    ∀ c : ℝ, c < 0 → IsCompact {x | x ∈ Ω ∧ ρ x ≤ c}

theorem SublevelComponent.hyperconvex (d : SublevelComponent O K A f a V)
    (p : ContinuousPSHOn O f) : Hyperconvex V :=
  ⟨d.isOpen,d.isConnected,d.compact.isBounded.subset subset_closure,
    _,d.negative_exhaustion p⟩

namespace InverseCapacity

theorem psh_const (Ω : Set E) (c : ℝ) : psh Ω (fun _ => c) := by
  apply (psh_domRestrict_iff (u := fun _ => c)).mpr
  exact ⟨continuousOn_const.upperSemicontinuousOn,fun _ _ _ _ _ =>
    (Real.circleAverage_const _ _ _).ge⟩

def ZeroLowerBoundary {X : Type*} [TopologicalSpace X] (u : X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ x, x ∉ K → -ε ≤ u x

theorem ZeroLowerBoundary.mono {X : Type*} [TopologicalSpace X] {u v : X → ℝ}
    (bd : ZeroLowerBoundary u) (le : u ≤ v) : ZeroLowerBoundary v := by
  intro ε he
  obtain ⟨K,ck,h⟩ := bd ε he
  exact ⟨K,ck,fun x hx => (h x hx).trans (le x)⟩

end InverseCapacity

theorem Hyperconvex.barrier (dom : Hyperconvex Ω) {H : Set Ω}
    (ch : IsCompact H) (ne : H.Nonempty) :
    ∃ u : Ω → ℝ, psh Ω u ∧ (∀ y, u y ∈ Icc (-1:ℝ) 0) ∧ (∀ y ∈ H, u y ≤ -1) ∧ ZeroLowerBoundary u := by
  obtain ⟨ρ,p,neg,cp⟩ := dom.exhaustion
  have reg : Continuous (Ω.domRestrict ρ) := continuousOn_iff_continuous_domRestrict.mp p.cont
  obtain ⟨z,_,mx⟩ := ch.exists_isMaxOn ne reg.continuousOn
  have hz := neg z z.property
  let s := (-ρ z)⁻¹
  have hs : 0 < s := inv_pos.mpr (neg_pos.mpr hz)
  have ps : ContinuousPSHOn Ω (fun x => s * ρ x) := by
    simpa only [add_zero] using p.const_mul_add hs 0
  have pc : ContinuousPSHOn Ω (fun _ => (-1:ℝ)) :=
    (show CircleSubmeanOn Ω (fun _ => (-1:ℝ)) from
      fun _ _ _ _ _ => (Real.circleAverage_const _ _ _).ge).psh continuousOn_const
  have pmax := pc.max ps
  refine ⟨Ω.domRestrict (fun x => max (-1) (s * ρ x)),
    psh_domRestrict_iff.mpr ⟨pmax.cont.upperSemicontinuousOn,pmax.circleSubmean⟩,
    fun y => ⟨le_max_left _ _,max_le (neg_nonpos.mpr zero_le_one)
      (mul_neg_of_pos_of_neg hs (neg y y.property)).le⟩,?_,?_⟩
  · intro y hy
    refine max_le le_rfl ?_
    refine (mul_le_mul_of_nonneg_left (show ρ y ≤ ρ z from mx hy) hs.le).trans_eq ?_
    rw [show s = -((ρ z)⁻¹) by simp [s],neg_mul,inv_mul_cancel₀ hz.ne]
  intro ε he
  let L := {x | x ∈ Ω ∧ ρ x ≤ -ε / s}
  have cl := cp _ (div_neg_of_neg_of_pos (neg_neg_of_pos he) hs)
  have sub : L ⊆ Ω := fun x hx => hx.1
  refine ⟨Subtype.val ⁻¹' L,Topology.IsInducing.subtypeVal.isCompact_preimage' cl
    (by rwa [Subtype.range_coe]),?_⟩
  intro x hx
  exact le_max_of_le_right (le_of_not_ge fun h : s * ρ x ≤ -ε =>
    hx ⟨x.property,(le_div_iff₀' hs).mpr h⟩)

end Kahler
