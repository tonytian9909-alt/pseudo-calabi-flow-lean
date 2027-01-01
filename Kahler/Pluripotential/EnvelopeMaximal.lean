module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.NhdsWithin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Piecewise

/-! # Local maximality of a two-obstacle envelope

A local competitor is represented by a function on the ambient space.
Only values on the open test set enter the comparison or the patch.
See Tian–Zheng, Claim 5.18.
-/
@[expose] public section
namespace Kahler.InverseCapacity
open Set Filter
open scoped Topology Classical

variable {X : Type*} [TopologicalSpace X] {O R S : Set X}
  {A : Set X → (X → ℝ) → Prop} {u v l P : X → ℝ}

def NearBoundary (U : Set X) (w u : X → ℝ) : Prop :=
  ∀ x ∈ frontier U, ∀ᶠ y in 𝓝[U] x, w y ≤ u y

def MaximalOn (A : Set X → (X → ℝ) → Prop) (O : Set X) (u : X → ℝ) : Prop :=
  ∀ U : Set X, IsOpen U → IsCompact (closure U) → closure U ⊆ O →
    ∀ w, A U w → NearBoundary U w u → ∀ x ∈ U, w x ≤ u x

/-- Closure under replacing P by its maximum with w on an open set. -/
def Pasting (A : Set X → (X → ℝ) → Prop) (P : X → ℝ) : Prop :=
  ∀ U, IsOpen U → ∀ w, A U w → NearBoundary U w P →
    A univ (U.piecewise (fun x => max (P x) (w x)) P)

/-- One argument for both regions. Outside the larger compact set take
l = u. Where P lies below a constant lower bound for u, take that
constant as l and use the maximum principle in place of maximality of u. -/
theorem envelope_maximal
    (env : IsGreatest {f | A univ f ∧ f ≤ u ∧ f ≤ v} P) (paste : Pasting A P)
    (left : MaximalOn A R l) (right : MaximalOn A S v)
    (hr : O ⊆ R) (hs : O ⊆ S) (lower : ∀ x ∈ O, P x ≤ l x) (upper : l ≤ u) :
    MaximalOn A O P := by
  intro U ho hc sub w hw near x hx
  have bd {f : X → ℝ} (le : ∀ y ∈ O, P y ≤ f y) : NearBoundary U w f := by
    intro y hy
    filter_upwards [near y hy, self_mem_nhdsWithin] with z hz mem
    exact hz.trans (le z (sub (subset_closure mem)))
  have a := left U ho hc (sub.trans hr) w hw (bd lower)
  have b := right U ho hc (sub.trans hs) w hw (bd fun y _ => env.1.2.2 y)
  have cmp {f : X → ℝ} (le : P ≤ f) (m : ∀ y ∈ U, w y ≤ f y) :
      U.piecewise (fun y => max (P y) (w y)) P ≤ f := by
    intro y
    by_cases h : y ∈ U
    · simpa only [piecewise, ite_eq_left h] using max_le (le y) (m y h)
    · simpa only [piecewise, ite_eq_right h] using le y
  have h := env.2 ⟨paste U ho w hw near, cmp env.1.2.1 (fun y m => (a y m).trans (upper y)),
    cmp env.1.2.2 b⟩ x
  simp only [piecewise, ite_eq_left hx] at h
  exact (le_max_right _ _).trans h

end Kahler.InverseCapacity
