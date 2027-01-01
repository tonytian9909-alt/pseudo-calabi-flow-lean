module

public import Kahler.RelativeDomain

/-! # Iteration of hyperconvex subdomains with relative capacity control

The successor is chosen from the current domain and scale. Its capacity
is always taken relative to the *preceding* domain. The very same
infinite sequence may be truncated at every terminal index.
-/
@[expose] public section
noncomputable section
namespace Kahler.InverseCapacity
open Set MeasureTheory

variable {m : ℕ}
local notation "B" => (Fin m → ℂ)

/-- The mass bound does not depend on the choice of the local operator. -/
def RelativeBound (U V : Set B) (a : ℝ) : Prop :=
  ∀ MA, LocalOperator U MA →
    relativeCapacity (psh U) MA (Subtype.val ⁻¹' closure V) ≤ ENNReal.ofReal a

structure NestedDomains (Ω : ℕ → Set B) (cost : ℕ → ℝ) : Prop where
  hyper : ∀ j, Hyperconvex (Ω j)
  inside : ∀ j, closure (Ω (j+1)) ⊆ Ω j
  bound : ∀ j, RelativeBound (Ω j) (Ω (j+1)) (cost j)

variable {Ω : ℕ → Set (Fin m → ℂ)} {cost : ℕ → ℝ}

/-- A general comparison of consecutive target sets suffices. The
construction has no metric, heat kernel or power law as a parameter. -/
theorem nested_domains {U : Set B} {S : ℕ → Set B}
    (hu : Hyperconvex U) (start : S 0 ⊆ U)
    (step : ∀ j : ℕ, ∀ V : Set B, Hyperconvex V → S j ⊆ V →
      ∃ W : Set B, Hyperconvex W ∧ S (j+1) ⊆ W ∧ closure W ⊆ V ∧ RelativeBound V W (cost j)) :
    ∃ Ω : ℕ → Set B, Ω 0 = U ∧ (∀ j, S j ⊆ Ω j) ∧ NestedDomains Ω cost := by
  let D (j : ℕ) := {V : Set B // Hyperconvex V ∧ S j ⊆ V}
  have next (j) (V : D j) := step j V.val V.property.1 V.property.2
  let advance (j) (V : D j) : D (j+1) :=
    ⟨(next j V).choose,(next j V).choose_spec.1,(next j V).choose_spec.2.1⟩
  let path : ∀ j, D j := Nat.rec (motive := D) ⟨U,hu,start⟩ advance
  exact ⟨fun j => (path j).val,rfl,fun j => (path j).property.2,fun j => (path j).property.1,
    fun j => (next j (path j)).choose_spec.2.2.1,
    fun j => (next j (path j)).choose_spec.2.2.2⟩

theorem NestedDomains.antitone (n : NestedDomains Ω cost) : Antitone Ω :=
  antitone_nat_of_succ_le (fun j => subset_closure.trans (n.inside j))

theorem NestedDomains.closure_subset (n : NestedDomains Ω cost) (j : ℕ) :
    closure (Ω j) ⊆ closure (Ω 0) := closure_mono (n.antitone (Nat.zero_le j))

theorem NestedDomains.compact (n : NestedDomains Ω cost) (j : ℕ) :
    IsCompact (closure (Ω j)) :=
  (n.hyper j).bounded.isCompact_closure

end Kahler.InverseCapacity
