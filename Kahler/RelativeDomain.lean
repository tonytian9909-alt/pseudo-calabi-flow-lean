module

public import Kahler.RelativeReferences
public import Kahler.RelativeSupPSH
public import Kahler.HyperconvexBall
import Mathlib.Tactic.Positivity

/-! # Relative capacity of one smaller hyperconvex domain

The domain is chosen once for all local measures and test functions.
The upper estimate holds for its closure, as needed at the next scale.
The contact identity, used for the energy, requires a further null-set
theorem which does not enter this construction.
-/
@[expose] public section
noncomputable section
namespace Kahler.InverseCapacity
open Set MeasureTheory
open scoped ContDiff

variable {m : ℕ} {Ω A K F : Set (Fin m → ℂ)} {H : Set Ω} {c : ℝ}
  {MA : (Ω → ℝ) → Measure Ω}
local notation "B" => (Fin m → ℂ)

theorem RelativeReferences.shrink (ref : RelativeReferences m) (hm : 0 < m)
    (dom : Hyperconvex Ω) (ch : IsCompact H) (ne : (interior H).Nonempty)
    (ck : IsCompact K) (ko : K ⊆ Ω) (cf : IsCompact F) (fo : F ⊆ Ω)
    (contact : ∀ x : Ω, x.val ∈ F → x ∈ interior H)
    (ac : IsConnected A) (ak : A ⊆ K) (hc : 0 < c)
    (gain : ∀ O : Set B, IsOpen O → K ⊆ O → ∀ u : B → ℝ,
      ContDiff ℝ ∞ u → ContinuousPSHOn O u → (∀ x ∈ K, u x < 0) →
      (∀ x ∈ F, u x ≤ -(1/2:ℝ)) → ∀ x ∈ A, u x ≤ -c) :
    ∃ V : Set B, Hyperconvex V ∧ A ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ Ω ∧
      ∀ MA, LocalOperator Ω MA →
        relativeCapacity (psh Ω) MA (Subtype.val ⁻¹' closure V) ≤
          ENNReal.ofReal (((c/3)^m)⁻¹) * relativeCapacity (psh Ω) MA H := by
  obtain ⟨h,reg,_⟩ := relativeSup_regularization (boundedPSH Ω) H
  have p := reg.psh dom.isOpen
  obtain ⟨V,hv,inc,cv,sub,low⟩ :=
    reg.shrink volume dom ch ne p ck ko cf fo contact ac ak hc gain
  refine ⟨V,hv,inc,cv,sub,fun MA ma => ?_⟩
  exact reg.capacity_le dom ch (ne.mono interior_subset) p ma (ref.comparison hm Ω dom MA ma)
    (ref.support hm Ω dom MA ma) (by positivity : 0 < c/3) low

/-- The actual relative extremal gives the positive energy data used
in the increment estimates. Local finiteness suffices on the compact
obstacle, with no assumed bound on the mass of the entire domain. -/
theorem RelativeReferences.extremal (ref : RelativeReferences m) (hm : 0 < m)
    (dom : Hyperconvex Ω) (ma : LocalOperator Ω MA) (gap : NegligibleGap Ω MA)
    (ch : IsCompact H) (ne : (interior H).Nonempty) :
    ∃ h : Ω → ℝ, UpperRegularization (relativeSup (boundedPSH Ω) H) h ∧
      psh Ω h ∧ ZeroLowerBoundary h ∧ (∀ x, h x ∈ Icc (-1:ℝ) 0) ∧
      relativeCapacity (psh Ω) MA H ≠ ⊤ ∧
      Extremal MA m h (relativeCapacity (psh Ω) MA H).toReal := by
  obtain ⟨h,reg,_⟩ := relativeSup_regularization (boundedPSH Ω) H
  have p := reg.psh dom.isOpen
  have bd := reg.mem (boundedPSH_const Ω (-1))
  have non := ne.mono interior_subset
  obtain ⟨full,mass,zero⟩ := reg.capacity_eq dom ch non p ma (ref.comparison hm Ω dom MA ma)
    (ref.support hm Ω dom MA ma) gap
  have bound (x : Ω) : |h x| ≤ 1 := abs_le.mpr ⟨(bd x).1,(bd x).2.trans zero_le_one⟩
  let := (ma h p ⟨1,bound⟩).locallyFinite
  have fin := mass.symm.trans_ne ch.measure_lt_top.ne
  have pos := ENNReal.toReal_pos (ma.capacity_pos dom.isOpen dom.bounded ne).ne' fin
  have val := ENNReal.ofReal_toReal fin
  refine ⟨h,reg,p,reg.boundary dom ch non,bd,fin,ma.extremal dom.isOpen p bd pos ch
    (full.trans (mass.trans val.symm)) (mass.trans val.symm) zero ?_⟩
  exact fun x hx => (le_of_not_gt fun lt => hx.2 ⟨hx.1,lt⟩).antisymm (bd x).1

end Kahler.InverseCapacity
