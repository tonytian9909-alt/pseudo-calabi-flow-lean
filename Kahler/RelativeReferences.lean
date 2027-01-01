module

public import Kahler.Pluripotential.ContactCapacity
public import Kahler.RelativeShrink

/-! # External inputs for relative extremal functions

The support input asserts neither a capacity value nor a subdomain
estimate. The upper bound does not require the negligibility theorem.
-/
@[expose] public section
noncomputable section
namespace Kahler.InverseCapacity
open Set MeasureTheory

variable {m : ℕ} {Ω : Set (Fin m → ℂ)} {MA : (Ω → ℝ) → Measure Ω}

/-- Klimek §4.5. Competitors can be truncated from below at -1. -/
def ExtremalSupport (Ω : Set (Fin m → ℂ)) (MA : (Ω → ℝ) → Measure Ω) : Prop :=
  ∀ H : Set Ω, IsCompact H → ∀ h, UpperRegularization (relativeSup (boundedPSH Ω) H) h →
    psh Ω h → MA h Hᶜ = 0

/-- Bedford–Taylor Proposition 5.1 for the relative supremum. -/
def NegligibleGap (Ω : Set (Fin m → ℂ)) (MA : (Ω → ℝ) → Measure Ω) : Prop :=
  ∀ H : Set Ω, IsCompact H → ∀ h, UpperRegularization (relativeSup (boundedPSH Ω) H) h →
    relativeCapacity (psh Ω) MA {x | relativeSup (boundedPSH Ω) H x < h x} = 0

/-- Błocki, Vienna notes, Theorem 3.2 and the support theorem. Both
are asserted only for the positive-dimensional hyperconvex case. -/
structure RelativeReferences (m : ℕ) : Prop where
  comparison : 0 < m → ∀ Ω : Set (Fin m → ℂ), Hyperconvex Ω →
    ∀ MA, LocalOperator Ω MA → SublevelComparison (psh Ω) MA
  support : 0 < m → ∀ Ω : Set (Fin m → ℂ), Hyperconvex Ω →
    ∀ MA, LocalOperator Ω MA → ExtremalSupport Ω MA

variable {H V : Set Ω} {h : Ω → ℝ} {γ : ℝ}

theorem UpperRegularization.capacity_le
    (reg : UpperRegularization (relativeSup (boundedPSH Ω) H) h)
    (dom : Hyperconvex Ω) (ch : IsCompact H) (ne : H.Nonempty) (p : psh Ω h)
    (ma : LocalOperator Ω MA) (cmp : SublevelComparison (psh Ω) MA) (support : ExtremalSupport Ω MA)
    (hg : 0 < γ) (low : ∀ x ∈ V, h x < -γ) :
    relativeCapacity (psh Ω) MA V ≤ ENNReal.ofReal ((γ^m)⁻¹) * relativeCapacity (psh Ω) MA H := by
  have bd := reg.mem (boundedPSH_const Ω (-1))
  have upper := ma.total_le_capacity dom.isOpen p bd (support H ch h reg p)
  have le := cmp.relativeCapacity_le (ma.affineScaling dom.isOpen)
    (fun _ hv _ d hs => (hv.affine hs d).1) p bd (reg.boundary dom ch ne) hg low
  exact le.trans (mul_le_mul_right upper _)

/-- Tian–Zheng (5.31) and the exceptional set used in (5.33). -/
theorem UpperRegularization.capacity_eq
    (reg : UpperRegularization (relativeSup (boundedPSH Ω) H) h)
    (dom : Hyperconvex Ω) (ch : IsCompact H) (ne : H.Nonempty) (p : psh Ω h)
    (ma : LocalOperator Ω MA) (cmp : SublevelComparison (psh Ω) MA) (support : ExtremalSupport Ω MA)
    (gap : NegligibleGap Ω MA) :
    MA h univ = MA h H ∧ MA h H = relativeCapacity (psh Ω) MA H ∧
      relativeCapacity (psh Ω) MA {x ∈ H | -1 < h x} = 0 := by
  have sub := reg.exceptional_subset (boundedPSH_const Ω (-1))
  have zero := bot_unique ((relativeCapacity_mono sub).trans_eq (gap H ch h reg))
  have eq := ma.contact_capacity dom.isOpen cmp p (reg.mem (boundedPSH_const Ω (-1)))
    (reg.boundary dom ch ne) (support H ch h reg p) zero
  exact ⟨eq.1,eq.2,zero⟩

end Kahler.InverseCapacity
