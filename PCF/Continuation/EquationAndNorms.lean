module

public import PCF.W1pEstimate.Modulus
public import Kahler.External

/-! # Cited analytic inputs for a normalized equation

The parameters are provided by a geometric application. Nothing here
asserts existence of a Kähler model or of an instance of a cited result.
-/
@[expose] public section
namespace PCF.ContinuationEstimates
open Set
variable {H X : Type*}

/-- H denotes normalized states. No specific evolution equation is imposed. -/
structure Equation (H X : Type*) where
  n : ℕ
  F : H → X → ℝ
  P : H → X → ℝ
  solution : (ℝ → H) → Set ℝ → Prop

/-- The moving and background exponents are kept distinct. -/
structure Norms (H : Type*) (n : ℕ) where
  p : ℝ
  q : ℝ
  α : ℝ
  p_gt : 1 < p
  q_gt : 2 * (n : ℝ) < q
  α_pos : 0 < α
  α_lt : α < 1
  grad : ℝ → H → ℝ
  background : ℝ → H → ℝ
  potential : ℝ → H → ℝ

namespace External

/-- Chen–Zheng uniqueness after identifying the two normalizations.
Uniform restart of a bounded family is a separate project input. -/
def Uniqueness (d : Equation H X) : Prop :=
  ∀ φ ψ S T, d.solution φ (Ico 0 S) → d.solution ψ (Ico 0 T) →
    φ 0 = ψ 0 → EqOn φ ψ (Ico 0 S ∩ Ico 0 T)

/-- Only the two references used by the finite-time criterion. -/
structure Continuation (d : Equation H X) (a : Norms H d.n) : Prop where
  chenHe : Kahler.External.ChenHe d.n a.q a.α a.background a.potential
  uniqueness : Uniqueness d

/-- Chen–Zheng Prop. 5.37 and Thm 5.38 (v3), as used in Cheng–Tian Thm 4.1, with
uniform constants over translated windows. Only needed for higher orders. -/
def InteriorSmoothing (d : Equation H X) (a : Norms H d.n) (size : ℕ → H → ℝ) : Prop :=
  ∀ B A L ε : ℝ, 0 < L → 0 < ε → ∀ k : ℕ, ∃ K : ℝ,
    ∀ φ I, d.solution φ I → ∀ s, Ico s (s+L) ⊆ I →
      (∀ t ∈ Ico s (s+L), ∀ x, |d.F (φ t) x| ≤ B) →
      (∀ t ∈ Ico s (s+L), a.potential a.α (φ t) ≤ A) →
      ∀ t ∈ Ico (s+ε) (s+L), size k (φ t) ≤ K

end External
end PCF.ContinuationEstimates
